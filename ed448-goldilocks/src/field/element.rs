use core::fmt::{self, Debug, Display, Formatter, LowerHex, UpperHex};
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::{
    AffinePoint, Decaf448, DecafPoint, Ed448, EdwardsPoint,
    curve::twedwards::extended::ExtendedPoint as TwistedExtendedPoint,
};
use elliptic_curve::{
    Field,
    array::Array,
    bigint::{
        NonZero, Odd, U448, U704, Word,
        consts::{U28, U56, U84, U88},
        cpubits,
    },
    ops::{BatchInvert, Reduce},
    zeroize::DefaultIsZeroes,
};
use hash2curve::MapToCurve;
use rand_core::TryRng;
use subtle::{
    Choice, ConditionallyNegatable, ConditionallySelectable, ConstantTimeEq, ConstantTimeLess,
    CtOption,
};

cpubits! {
    32 => {
        use fiat_crypto::p448_solinas_32::*;
        const LIMBS: usize = 16;
    }
    64 => {
        use fiat_crypto::p448_solinas_64::*;
        const LIMBS: usize = 8;
    }
}

const MODULUS: Odd<U448> = Odd::<U448>::from_be_hex(
    "fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
);

/// One field value has more than one limb form, so only `to_bytes` gives a unique form.
#[derive(Clone, Copy)]
pub struct FieldElement(fiat_p448_tight_field_element);

/// A sum or a difference before the carry. Only a product, a square or a carry accepts it.
#[derive(Clone, Copy)]
pub struct LooseFieldElement(fiat_p448_loose_field_element);

impl Debug for LooseFieldElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "LooseFieldElement({:x})", self.carry())
    }
}

impl LooseFieldElement {
    fn carry(&self) -> FieldElement {
        let mut tight = fiat_p448_tight_field_element([0; LIMBS]);
        fiat_p448_carry(&mut tight, &self.0);
        FieldElement(tight)
    }

    pub(crate) fn square(&self) -> FieldElement {
        let mut square = fiat_p448_tight_field_element([0; LIMBS]);
        fiat_p448_carry_square(&mut square, &self.0);
        FieldElement(square)
    }
}

impl Mul for LooseFieldElement {
    type Output = FieldElement;

    fn mul(self, other: LooseFieldElement) -> FieldElement {
        let mut product = fiat_p448_tight_field_element([0; LIMBS]);
        fiat_p448_carry_mul(&mut product, &self.0, &other.0);
        FieldElement(product)
    }
}

impl Default for FieldElement {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Display for FieldElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:x}", self.to_uint())
    }
}

impl Debug for FieldElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "FieldElement({:x})", self.to_uint())
    }
}

impl LowerHex for FieldElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:x}", self.to_uint())
    }
}

impl UpperHex for FieldElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:X}", self.to_uint())
    }
}

impl BatchInvert for FieldElement {}

impl ConstantTimeEq for FieldElement {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.to_bytes().ct_eq(&other.to_bytes())
    }
}

impl ConditionallySelectable for FieldElement {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let limbs = <[Word; LIMBS]>::conditional_select(&a.0.0, &b.0.0, choice);
        Self(fiat_p448_tight_field_element(limbs))
    }
}

impl PartialEq for FieldElement {
    fn eq(&self, other: &FieldElement) -> bool {
        self.ct_eq(other).into()
    }
}
impl Eq for FieldElement {}

impl Reduce<Array<u8, U84>> for FieldElement {
    fn reduce(value: &Array<u8, U84>) -> Self {
        const SEMI_WIDE_MODULUS: NonZero<U704> = NonZero::<U704>::new_unwrap(U704::from_be_hex(
            "0000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        ));
        let mut tmp = Array::<u8, U88>::default();
        tmp[4..].copy_from_slice(&value[..]);

        let mut num = U704::from_be_slice(&tmp[..]);
        num %= SEMI_WIDE_MODULUS;

        let bytes =
            <[u8; 56]>::try_from(&num.to_le_bytes()[..56]).expect("slice is the wrong length");
        FieldElement::from_bytes(&bytes)
    }
}

impl Reduce<Array<u8, U56>> for FieldElement {
    fn reduce(value: &Array<u8, U56>) -> Self {
        FieldElement::from_bytes(&value.0)
    }
}

impl DefaultIsZeroes for FieldElement {}

impl Add<&FieldElement> for &FieldElement {
    type Output = FieldElement;

    fn add(self, other: &FieldElement) -> FieldElement {
        self.add_loose(other).carry()
    }
}

define_add_variants!(
    LHS = FieldElement,
    RHS = FieldElement,
    Output = FieldElement
);

impl AddAssign for FieldElement {
    fn add_assign(&mut self, other: FieldElement) {
        *self = *self + other;
    }
}

impl AddAssign<&FieldElement> for FieldElement {
    fn add_assign(&mut self, other: &FieldElement) {
        *self = *self + *other;
    }
}

impl Sub<&FieldElement> for &FieldElement {
    type Output = FieldElement;

    fn sub(self, other: &FieldElement) -> FieldElement {
        self.sub_loose(other).carry()
    }
}

define_sub_variants!(
    LHS = FieldElement,
    RHS = FieldElement,
    Output = FieldElement
);

impl SubAssign for FieldElement {
    fn sub_assign(&mut self, other: FieldElement) {
        *self = *self - other;
    }
}

impl SubAssign<&FieldElement> for FieldElement {
    fn sub_assign(&mut self, other: &FieldElement) {
        *self = *self - *other;
    }
}

impl Mul<&FieldElement> for &FieldElement {
    type Output = FieldElement;

    fn mul(self, other: &FieldElement) -> FieldElement {
        self.relax() * other.relax()
    }
}

define_mul_variants!(
    LHS = FieldElement,
    RHS = FieldElement,
    Output = FieldElement
);

impl MulAssign<&FieldElement> for FieldElement {
    fn mul_assign(&mut self, other: &FieldElement) {
        *self = *self * *other;
    }
}

impl MulAssign for FieldElement {
    fn mul_assign(&mut self, other: FieldElement) {
        *self = *self * other;
    }
}

impl Neg for &FieldElement {
    type Output = FieldElement;

    fn neg(self) -> FieldElement {
        -*self
    }
}

impl Neg for FieldElement {
    type Output = FieldElement;

    fn neg(self) -> FieldElement {
        self.neg_loose().carry()
    }
}

impl MapToCurve for Ed448 {
    type SecurityLevel = U28;
    type FieldElement = FieldElement;
    type Length = U84;

    fn map_to_curve(element: FieldElement) -> EdwardsPoint {
        element.map_to_curve_elligator2().isogeny().to_edwards()
    }
}

impl MapToCurve for Decaf448 {
    type SecurityLevel = U28;
    type FieldElement = FieldElement;
    type Length = U56;

    fn map_to_curve(element: FieldElement) -> DecafPoint {
        DecafPoint(element.map_to_curve_decaf448())
    }
}

impl Sum for FieldElement {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(Add::add).unwrap_or(Self::ZERO)
    }
}

impl<'a> Sum<&'a FieldElement> for FieldElement {
    fn sum<I: Iterator<Item = &'a FieldElement>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for FieldElement {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(Mul::mul).unwrap_or(Self::ONE)
    }
}

impl<'a> Product<&'a FieldElement> for FieldElement {
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().product()
    }
}

impl Field for FieldElement {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;

    fn try_random<R: TryRng + ?Sized>(rng: &mut R) -> Result<Self, R::Error> {
        let mut bytes = [0; 56];

        loop {
            rng.try_fill_bytes(&mut bytes)?;
            if let Some(fe) = Self::from_repr(&bytes).into() {
                return Ok(fe);
            }
        }
    }

    fn square(&self) -> Self {
        self.square()
    }

    fn double(&self) -> Self {
        self.double()
    }

    fn invert(&self) -> CtOption<Self> {
        CtOption::from(self.to_uint().invert_odd_mod(&MODULUS))
            .map(|inverse| Self::from_uint(&inverse))
    }

    fn sqrt(&self) -> CtOption<Self> {
        let sqrt = self.unchecked_sqrt();
        CtOption::new(sqrt, sqrt.square().ct_eq(self))
    }

    fn sqrt_ratio(num: &Self, div: &Self) -> (Choice, Self) {
        let (result, is_square) = Self::sqrt_ratio(num, div);
        (is_square, result)
    }
}

impl FieldElement {
    pub const A_PLUS_TWO_OVER_FOUR: Self = Self::from_be_hex(
        "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098aa",
    );
    pub const DECAF_FACTOR: Self = Self::from_be_hex(
        "22d962fbeb24f7683bf68d722fa26aa0a1f1a7b8a5b8d54b64a2d780968c14ba839a66f4fd6eded260337bf6aa20ce529642ef0f45572736",
    );
    pub const EDWARDS_D: Self = Self::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff6756",
    );
    pub const J: Self = Self::from_u64(156326);
    pub const MINUS_ONE: Self = Self::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffe",
    );
    pub const NEG_EDWARDS_D: Self = Self::from_be_hex(
        "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098a9",
    );
    pub const NEG_FOUR_TIMES_TWISTED_D: Self = Self::from_be_hex(
        "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262a8",
    );
    pub const ONE: Self = Self::from_u64(1);
    pub const TWO: Self = Self::from_u64(2);
    pub const TWISTED_D: Self = Self::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff6755",
    );
    pub const TWO_TIMES_TWISTED_D: Self = Self::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeceab",
    );
    pub const Z: Self = Self::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffe",
    );
    pub const ZERO: Self = Self::from_u64(0);

    pub(crate) const fn from_be_hex(hex: &str) -> Self {
        Self::from_uint(&U448::from_be_hex(hex))
    }

    pub(crate) const fn from_u64(integer: u64) -> Self {
        Self::from_uint(&U448::from_u64(integer))
    }

    const fn from_uint(integer: &U448) -> Self {
        let encoding = integer.to_le_bytes();
        let mut bytes = [0u8; 56];
        let mut index = 0;
        while index < bytes.len() {
            bytes[index] = encoding.as_slice()[index];
            index += 1;
        }
        Self::from_bytes(&bytes)
    }

    fn to_uint(self) -> U448 {
        U448::from_le_slice(&self.to_bytes())
    }

    pub(crate) const fn relax(&self) -> LooseFieldElement {
        let mut loose = fiat_p448_loose_field_element([0; LIMBS]);
        fiat_p448_relax(&mut loose, &self.0);
        LooseFieldElement(loose)
    }

    pub(crate) fn add_loose(&self, other: &Self) -> LooseFieldElement {
        let mut sum = fiat_p448_loose_field_element([0; LIMBS]);
        fiat_p448_add(&mut sum, &self.0, &other.0);
        LooseFieldElement(sum)
    }

    pub(crate) fn sub_loose(&self, other: &Self) -> LooseFieldElement {
        let mut difference = fiat_p448_loose_field_element([0; LIMBS]);
        fiat_p448_sub(&mut difference, &self.0, &other.0);
        LooseFieldElement(difference)
    }

    pub(crate) fn neg_loose(&self) -> LooseFieldElement {
        let mut negation = fiat_p448_loose_field_element([0; LIMBS]);
        fiat_p448_opp(&mut negation, &self.0);
        LooseFieldElement(negation)
    }

    pub fn is_negative(&self) -> Choice {
        Choice::from(self.to_bytes()[0] & 1)
    }

    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Inverts a field element
    pub fn invert(&self) -> Self {
        Field::invert(self).unwrap_or(Self::ZERO)
    }

    pub fn square(&self) -> Self {
        self.relax().square()
    }

    /// Squares a field element  `n` times
    fn square_n<const N: u32>(&self) -> FieldElement {
        let mut result = *self;

        for _ in 0..N {
            result = result.square();
        }

        result
    }

    pub fn is_square(&self) -> Choice {
        self.inverse_square_root().1 | self.is_zero()
    }

    pub fn unchecked_sqrt(&self) -> FieldElement {
        // Candidate root is y = x^((p+1)/4).
        // We have: (p+1)/4 = 2^446 - 2^222
        let z = *self;
        let zp2 = z.square() * z;
        let zp3 = zp2.square() * z;
        let zp4 = zp3.square() * z;
        let zp7 = zp4.square_n::<3>() * zp3;
        let zp14 = zp7.square_n::<7>() * zp7;
        let zp28 = zp14.square_n::<14>() * zp14;
        let zp56 = zp28.square_n::<28>() * zp28;
        let zp112 = zp56.square_n::<56>() * zp56;
        let zp224 = zp112.square_n::<112>() * zp112;
        zp224.square_n::<222>()
    }

    pub fn to_bytes(self) -> [u8; 56] {
        let mut bytes = [0u8; 56];
        fiat_p448_to_bytes(&mut bytes, &self.0);
        bytes
    }

    pub fn to_bytes_extended(self) -> [u8; 57] {
        let mut bytes = [0u8; 57];
        bytes[..56].copy_from_slice(&self.to_bytes());
        bytes
    }

    pub const fn from_bytes(bytes: &[u8; 56]) -> Self {
        let mut limbs = fiat_p448_tight_field_element([0; LIMBS]);
        fiat_p448_from_bytes(&mut limbs, bytes);
        Self(limbs)
    }

    pub fn from_bytes_extended(bytes: &[u8; 57]) -> Self {
        let mut repr = [0u8; 56];
        repr.copy_from_slice(&bytes[..56]);
        Self::from_bytes(&repr)
    }

    pub fn from_repr(bytes: &[u8; 56]) -> CtOption<Self> {
        let is_some = U448::from_le_slice(bytes).ct_lt(&MODULUS);
        CtOption::new(Self::from_bytes(bytes), is_some)
    }

    pub fn double(&self) -> Self {
        self + self
    }

    /// Computes the inverse square root of a field element
    /// Returns the result and a boolean to indicate whether self
    /// was a Quadratic residue
    pub(crate) fn inverse_square_root(&self) -> (FieldElement, Choice) {
        let (mut l0, mut l1, mut l2);

        l1 = self.square();
        l2 = l1 * self;
        l1 = l2.square();
        l2 = l1 * self;
        l1 = l2.square_n::<3>();
        l0 = l2 * l1;
        l1 = l0.square_n::<3>();
        l0 = l2 * l1;
        l2 = l0.square_n::<9>();
        l1 = l0 * l2;
        l0 = l1.square();
        l2 = l0 * self;
        l0 = l2.square_n::<18>();
        l2 = l1 * l0;
        l0 = l2.square_n::<37>();
        l1 = l2 * l0;
        l0 = l1.square_n::<37>();
        l1 = l2 * l0;
        l0 = l1.square_n::<111>();
        l2 = l1 * l0;
        l0 = l2.square();
        l1 = l0 * self;
        l0 = l1.square_n::<223>();
        l1 = l2 * l0;
        l2 = l1.square();
        l0 = l2 * self;

        let is_residue = l0.ct_eq(&FieldElement::ONE);
        (l1, is_residue)
    }

    /// Computes the square root ratio of two elements
    pub(crate) fn sqrt_ratio(u: &FieldElement, v: &FieldElement) -> (FieldElement, Choice) {
        // Compute sqrt(1/(uv))
        let x = *u * v;
        let (inv_sqrt_x, is_res) = x.inverse_square_root();
        // Return u * sqrt(1/(uv)) == sqrt(u/v). However, since this trick only works
        // for u != 0, check for that case explicitly (when u == 0 then inv_sqrt_x
        // will be zero, which is what we want, but is_res will be 0)
        let zero_u = u.ct_eq(&FieldElement::ZERO);
        (inv_sqrt_x * u, zero_u | is_res)
    }

    pub(crate) fn div_by_2(&self) -> FieldElement {
        const HALF: FieldElement = FieldElement::from_be_hex(
            "7fffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000",
        );
        self * HALF
    }

    pub(crate) fn map_to_curve_elligator2(&self) -> AffinePoint {
        let mut t1 = self.square(); // 1.   t1 = u^2
        t1 *= Self::Z; // 2.   t1 = Z * t1              // Z * u^2
        let e1 = t1.ct_eq(&Self::MINUS_ONE); // 3.   e1 = t1 == -1            // exceptional case: Z * u^2 == -1
        t1.conditional_assign(&Self::ZERO, e1); // 4.   t1 = CMOV(t1, 0, e1)     // if t1 == -1, set t1 = 0
        let mut x1 = t1 + Self::ONE; // 5.   x1 = t1 + 1
        x1 = x1.invert(); // 6.   x1 = inv0(x1)
        x1 *= -Self::J; // 7.   x1 = -A * x1             // x1 = -A / (1 + Z * u^2)
        let mut gx1 = x1 + Self::J; // 8.  gx1 = x1 + A
        gx1 *= x1; // 9.  gx1 = gx1 * x1
        gx1 += Self::ONE; // 10. gx1 = gx1 + B
        gx1 *= x1; // 11. gx1 = gx1 * x1            // gx1 = x1^3 + A * x1^2 + B * x1
        let x2 = -x1 - Self::J; // 12.  x2 = -x1 - A
        let gx2 = t1 * gx1; // 13. gx2 = t1 * gx1
        let e2 = gx1.is_square(); // 14.  e2 = is_square(gx1)
        let x = Self::conditional_select(&x2, &x1, e2); // 15.   x = CMOV(x2, x1, e2)    // If is_square(gx1), x = x1, else x = x2
        let y2 = Self::conditional_select(&gx2, &gx1, e2); // 16.  y2 = CMOV(gx2, gx1, e2)  // If is_square(gx1), y2 = gx1, else y2 = gx2
        let mut y = y2.unchecked_sqrt(); // 17.   y = sqrt(y2)
        let e3 = y.is_negative(); // 18.  e3 = sgn0(y) == 1
        y.conditional_negate(e2 ^ e3); //       y = CMOV(-y, y, e2 xor e3)
        AffinePoint { x, y }
    }

    // See https://www.shiftleft.org/papers/decaf/decaf.pdf#section.A.3.
    // Implementation copied from <https://sourceforge.net/p/ed448goldilocks/code/ci/e5cc6240690d3ffdfcbdb1e4e851954b789cd5d9/tree/src/per_curve/elligator.tmpl.c#l28>.
    pub(crate) fn map_to_curve_decaf448(&self) -> TwistedExtendedPoint {
        const ONE_MINUS_TWO_D: FieldElement = FieldElement::from_u64(78163);

        let r = -self.square();

        let a = r - Self::ONE;
        let b = a * Self::EDWARDS_D;
        let a = b + Self::ONE;
        let b = b - r;
        let c = a * b;

        let a = r + Self::ONE;
        let n = a * ONE_MINUS_TWO_D;

        let a = c * n;
        let (b, square) = a.inverse_square_root();
        let c = Self::conditional_select(self, &Self::ONE, square);
        let e = b * c;

        let mut a = n * e;
        a.conditional_negate(!a.is_negative() ^ square);

        let c = e * ONE_MINUS_TWO_D;
        let b = c.square();
        let e = r - Self::ONE;
        let c = b * e;
        let mut b = c * n;
        b.conditional_negate(square);
        let b = b - Self::ONE;

        let c = a.square();
        let a = a.double();
        let e = c + Self::ONE;
        let T = a * e;
        let X = a * b;
        let a = Self::ONE - c;
        let Y = e * a;
        let Z = a * b;

        TwistedExtendedPoint { X, Y, Z, T }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use elliptic_curve::consts::U32;
    use hash2curve::{ExpandMsg, ExpandMsgXof, Expander};
    use hex_literal::hex;
    use proptest::property_test;
    use rand_core::{Rng, SeedableRng};
    use shake::Shake256;

    const P: NonZero<U448> = NonZero::<U448>::new_unwrap(U448::from_be_hex(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    ));

    fn le_bytes(integer: &U448) -> [u8; 56] {
        let mut bytes = [0u8; 56];
        bytes.copy_from_slice(&integer.to_le_bytes()[..56]);
        bytes
    }

    /// Integers at the limits of the limbs and of the modulus, also above the modulus.
    fn edge_values() -> [[u8; 56]; 14] {
        let bit = |position: u32| U448::ONE.shl_vartime(position);
        [
            U448::ZERO,
            U448::ONE,
            bit(1),
            bit(56).wrapping_sub(&U448::ONE),
            bit(56),
            bit(224).wrapping_sub(&U448::ONE),
            bit(224),
            bit(224).wrapping_add(&U448::ONE),
            bit(447),
            P.shr_vartime(1),
            P.wrapping_sub(&U448::ONE),
            *P,
            P.wrapping_add(&U448::ONE),
            U448::MAX,
        ]
        .map(|integer| le_bytes(&integer))
    }

    fn integer(bytes: &[u8; 56]) -> U448 {
        U448::from_le_slice(bytes).rem_vartime(&P)
    }

    fn value(element: FieldElement) -> U448 {
        U448::from_le_slice(&element.to_bytes())
    }

    fn product(lhs: &U448, rhs: &U448) -> U448 {
        U448::rem_wide_vartime(lhs.widening_mul(rhs), &P)
    }

    fn random_bytes(rng: &mut impl Rng) -> [u8; 56] {
        let mut bytes = [0u8; 56];
        rng.fill_bytes(&mut bytes);
        bytes
    }

    fn assert_arithmetic_matches_the_integers(lhs_bytes: &[u8; 56], rhs_bytes: &[u8; 56]) {
        let lhs = FieldElement::from_bytes(lhs_bytes);
        let rhs = FieldElement::from_bytes(rhs_bytes);
        let (x, y) = (integer(lhs_bytes), integer(rhs_bytes));

        assert_eq!(value(lhs + rhs), x.add_mod(&y, &P));
        assert_eq!(value(lhs - rhs), x.sub_mod(&y, &P));
        assert_eq!(value(lhs * rhs), product(&x, &y));
        assert_eq!(value(-lhs), x.neg_mod(&P));
        assert_eq!(value(lhs.square()), product(&x, &x));
        assert_eq!(value(lhs.double()), x.add_mod(&x, &P));
    }

    fn assert_from_okm(dst: &[u8], msgs: &[(&[u8], [u8; 56], [u8; 56])]) {
        for (msg, expected_u0, expected_u1) in msgs {
            let mut expander = <ExpandMsgXof<Shake256> as ExpandMsg<U32>>::expand_message(
                &[*msg],
                &[dst],
                (84 * 2).try_into().unwrap(),
            )
            .unwrap();

            let mut data = Array::<u8, U84>::default();
            expander.fill_bytes(&mut data).unwrap();
            let u0 = FieldElement::reduce(&data);

            let mut e_u0 = *expected_u0;
            e_u0.reverse();
            let mut e_u1 = *expected_u1;
            e_u1.reverse();

            assert_eq!(u0.to_bytes(), e_u0);
            expander.fill_bytes(&mut data).unwrap();
            let u1 = FieldElement::reduce(&data);
            assert_eq!(u1.to_bytes(), e_u1);
        }
    }

    #[test]
    fn from_okm_curve448() {
        const DST: &[u8] = b"QUUX-V01-CS02-with-curve448_XOF:SHAKE256_ELL2_RO_";
        const MSGS: &[(&[u8], [u8; 56], [u8; 56])] = &[
            (b"", hex!("c704c7b3d3b36614cf3eedd0324fe6fe7d1402c50efd16cff89ff63f50938506280d3843478c08e24f7842f4e3ef45f6e3c4897f9d976148"), hex!("c25427dc97fff7a5ad0a78654e2c6c27b1c1127b5b53c7950cd1fd6edd2703646b25f341e73deedfebf022d1d3cecd02b93b4d585ead3ed7")),
            (b"abc", hex!("2dd95593dfee26fe0d218d3d9a0a23d9e1a262fd1d0b602483d08415213e75e2db3c69b0a5bc89e71bcefc8c723d2b6a0cf263f02ad2aa70"), hex!("272e4c79a1290cc6d2bc4f4f9d31bf7fbe956ca303c04518f117d77c0e9d850796fc3e1e2bcb9c75e8eaaded5e150333cae9931868047c9d")),
            (b"abcdef0123456789", hex!("6aab71a38391639f27e49eae8b1cb6b7172a1f478190ece293957e7cdb2391e7cc1c4261970d9c1bbf9c3915438f74fbd7eb5cd4d4d17ace"), hex!("c80b8380ca47a3bcbf76caa75cef0e09f3d270d5ee8f676cde11aedf41aaca6741bd81a86232bd336ccb42efad39f06542bc06a67b65909e")),
            (b"q128_qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq", hex!("cb5c27e51f9c18ee8ffdb6be230f4eb4f2c2481963b2293484f08da2241c1ff59f80978e6defe9d70e34abba2fcbe12dc3a1eb2c5d3d2e4a"), hex!("c895e8afecec5466e126fa70fc4aa784b8009063afb10e3ee06a9b22318256aa8693b0c85b955cf2d6540b8ed71e729af1b8d5ca3b116cd7")),
            (b"a512_aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", hex!("8cba93a007bb2c801b1769e026b1fa1640b14a34cf3029db3c7fd6392745d6fec0f7870b5071d6da4402cedbbde28ae4e50ab30e1049a238"), hex!("4223746145069e4b8a981acc3404259d1a2c3ecfed5d864798a89d45f81a2c59e2d40eb1d5f0fe11478cbb2bb30246dd388cb932ad7bb330")),
        ];

        // TODO: This should be `Curve448FieldElement`.
        assert_from_okm(DST, MSGS);
    }

    #[test]
    fn from_okm_edwards448() {
        const DST: &[u8] = b"QUUX-V01-CS02-with-edwards448_XOF:SHAKE256_ELL2_RO_";
        const MSGS: &[(&[u8], [u8; 56], [u8; 56])] = &[
            (b"", hex!("0847c5ebf957d3370b1f98fde499fb3e659996d9fc9b5707176ade785ba72cd84b8a5597c12b1024be5f510fa5ba99642c4cec7f3f69d3e7"), hex!("f8cbd8a7ae8c8deed071f3ac4b93e7cfcb8f1eac1645d699fd6d3881cb295a5d3006d9449ed7cad412a77a1fe61e84a9e41d59ef384d6f9a")),
            (b"abc", hex!("04d975cd938ab49be3e81703d6a57cca84ed80d2ff6d4756d3f22947fb5b70ab0231f0087cbfb4b7cae73b41b0c9396b356a4831d9a14322"), hex!("2547ca887ac3db7b5fad3a098aa476e90078afe1358af6c63d677d6edfd2100bc004e0f5db94dd2560fc5b308e223241d00488c9ca6b0ef2")),
            (b"abcdef0123456789", hex!("10659ce25588db4e4be6f7c791a79eb21a7f24aaaca76a6ca3b83b80aaf95aa328fe7d569a1ac99f9cd216edf3915d72632f1a8b990e250c"), hex!("9243e5b6c480683fd533e81f4a778349a309ce00bd163a29eb9fa8dbc8f549242bef33e030db21cffacd408d2c4264b93e476c6a8590e7aa")),
            (b"q128_qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq", hex!("c80390020e578f009ead417029eff6cd0926110922db63ab98395e3bdfdd5d8a65b1a2b8d495dc8c5e59b7f3518731f7dfc0f93ace5dee4b"), hex!("1c4dc6653a445bbef2add81d8e90a6c8591a788deb91d0d3f1519a2e4a460313041b77c1b0817f2e80b388e5c3e49f37d787dc1f85e4324a")),
            (b"a512_aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", hex!("163c79ab0210a4b5e4f44fb19437ea965bf5431ab233ef16606f0b03c5f16a3feb7d46a5a675ce8f606e9c2bf74ee5336c54a1e54919f13f"), hex!("f99666bde4995c4088333d6c2734687e815f80a99c6da02c47df4b51f6c9d9ed466b4fecf7d9884990a8e0d0be6907fa437e0b1a27f49265")),
        ];

        assert_from_okm(DST, MSGS);
    }

    #[test]
    fn get_constants() {
        let m1 = -FieldElement::ONE;
        assert_eq!(m1, FieldElement::MINUS_ONE);
    }

    #[test]
    fn sqrt() {
        for &n in &[1u8, 4, 9, 16, 25, 36, 49, 64] {
            let mut bytes = [0u8; 56];
            bytes[0] = n;

            let fe = FieldElement::from_bytes(&bytes);
            let sqrt = fe.sqrt().unwrap();
            assert_eq!(sqrt.square(), fe);
        }

        let nine = FieldElement::from_bytes(&[
            0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
        let three = FieldElement::from_bytes(&[
            0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
        assert_eq!(three, nine.unchecked_sqrt());
    }

    /// The field must give the results of the integers modulo p for each input, also for the
    /// inputs that are not reduced and for the limits of the limbs.
    #[test]
    fn arithmetic_matches_the_integers_on_edge_values() {
        for lhs in &edge_values() {
            for rhs in &edge_values() {
                assert_arithmetic_matches_the_integers(lhs, rhs);
            }
        }
    }

    #[property_test]
    fn arithmetic_matches_the_integers(lhs: [u8; 56], rhs: [u8; 56]) {
        assert_arithmetic_matches_the_integers(&lhs, &rhs);
    }

    /// The result of one operation is the input of the next one, so the internal form of an
    /// element must stay valid over many operations.
    #[test]
    fn operation_chains_match_the_integers() {
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(448);
        let mut element = FieldElement::ONE;
        let mut expected = U448::ONE;

        for step in 0..4000 {
            let bytes = match rng.next_u32() % 4 {
                0 => edge_values()[rng.next_u32() as usize % edge_values().len()],
                _ => random_bytes(&mut rng),
            };
            let (operand, operand_integer) = (FieldElement::from_bytes(&bytes), integer(&bytes));

            (element, expected) = match rng.next_u32() % 7 {
                0 => (element + operand, expected.add_mod(&operand_integer, &P)),
                1 => (element - operand, expected.sub_mod(&operand_integer, &P)),
                2 => (operand - element, operand_integer.sub_mod(&expected, &P)),
                3 => (element * operand, product(&expected, &operand_integer)),
                4 => (element.square(), product(&expected, &expected)),
                5 => (-element, expected.neg_mod(&P)),
                _ => (element.double(), expected.add_mod(&expected, &P)),
            };
            assert_eq!(value(element), expected, "step {step}");
        }
    }

    /// `to_bytes` is the encoding of points, so it must give the reduced integer.
    #[test]
    fn bytes_are_reduced() {
        for bytes in &edge_values() {
            let element = FieldElement::from_bytes(bytes);
            assert_eq!(element.to_bytes(), le_bytes(&integer(bytes)));

            let mut extended = [0xff; 57];
            extended[..56].copy_from_slice(bytes);
            assert_eq!(FieldElement::from_bytes_extended(&extended), element);
            assert_eq!(element.to_bytes_extended()[..56], element.to_bytes());
            assert_eq!(element.to_bytes_extended()[56], 0);
        }
    }

    /// The decoders reject the encodings that are not canonical through `from_repr`.
    #[test]
    fn from_repr_accepts_only_reduced_bytes() {
        for bytes in &edge_values() {
            let reduced = U448::from_le_slice(bytes) < *P;
            let element = FieldElement::from_repr(bytes);
            assert_eq!(bool::from(element.is_some()), reduced);
            if reduced {
                assert_eq!(element.unwrap().to_bytes(), *bytes);
            }
        }
    }

    /// One field value can have more than one internal form. The comparisons and the sign must
    /// use the value, because the point encodings and the on-curve checks depend on them.
    #[test]
    fn comparisons_use_the_reduced_value() {
        let modulus = FieldElement::from_bytes(&le_bytes(&P));
        let modulus_plus_one = FieldElement::from_bytes(&le_bytes(&P.wrapping_add(&U448::ONE)));
        let zeros = [
            modulus,
            FieldElement::ZERO - FieldElement::ZERO,
            FieldElement::MINUS_ONE + FieldElement::ONE,
            -FieldElement::ZERO,
            FieldElement::ONE - modulus_plus_one,
        ];
        let ones = [
            modulus_plus_one,
            FieldElement::MINUS_ONE + FieldElement::TWO,
            -FieldElement::MINUS_ONE,
            FieldElement::MINUS_ONE.square(),
        ];

        for zero in zeros {
            assert_eq!(zero, FieldElement::ZERO);
            assert!(bool::from(zero.is_zero()));
            assert!(!bool::from(zero.is_negative()));
            assert_ne!(zero, FieldElement::ONE);
        }
        for one in ones {
            assert_eq!(one, FieldElement::ONE);
            assert!(!bool::from(one.is_zero()));
            assert!(bool::from(one.is_negative()));
        }
        assert!(!bool::from(FieldElement::MINUS_ONE.is_negative()));
        assert!(bool::from((-FieldElement::TWO).is_negative()));
    }

    /// The text forms print the reduced integer in big endian order.
    #[test]
    #[cfg(feature = "alloc")]
    fn text_forms_print_the_reduced_integer() {
        use alloc::format;

        const DECAF_FACTOR: &str = "22d962fbeb24f7683bf68d722fa26aa0a1f1a7b8a5b8d54b64a2d780968c14ba839a66f4fd6eded260337bf6aa20ce529642ef0f45572736";
        let element = FieldElement::DECAF_FACTOR;
        assert_eq!(format!("{element}"), DECAF_FACTOR);
        assert_eq!(format!("{element:x}"), DECAF_FACTOR);
        assert_eq!(format!("{element:X}"), DECAF_FACTOR.to_uppercase());
        assert_eq!(
            format!("{element:?}"),
            format!("FieldElement({DECAF_FACTOR})")
        );

        let modulus_plus_one = FieldElement::from_bytes(&le_bytes(&P.wrapping_add(&U448::ONE)));
        assert_eq!(format!("{modulus_plus_one}"), format!("{:0>112}", 1));

        let loose_one = FieldElement::MINUS_ONE.add_loose(&FieldElement::TWO);
        assert_eq!(
            format!("{loose_one:?}"),
            format!("LooseFieldElement({:0>112})", 1)
        );
    }

    /// A wrong byte order or a wrong reduction of a constant gives another curve.
    #[test]
    fn constants_have_their_values() {
        let small = |integer: u64| FieldElement::from_bytes(&le_bytes(&U448::from_u64(integer)));

        assert_eq!(FieldElement::ZERO.to_bytes(), [0; 56]);
        assert_eq!(FieldElement::default().to_bytes(), [0; 56]);
        assert_eq!(FieldElement::ONE, small(1));
        assert_eq!(FieldElement::TWO, small(2));
        assert_eq!(FieldElement::MINUS_ONE, -small(1));
        assert_eq!(FieldElement::Z, -small(1));
        assert_eq!(FieldElement::J, small(156326));
        assert_eq!(FieldElement::A_PLUS_TWO_OVER_FOUR, small(39082));
        assert_eq!(FieldElement::EDWARDS_D, -small(39081));
        assert_eq!(FieldElement::NEG_EDWARDS_D, small(39081));
        assert_eq!(FieldElement::TWISTED_D, -small(39082));
        assert_eq!(FieldElement::TWO_TIMES_TWISTED_D, -small(78164));
        assert_eq!(FieldElement::NEG_FOUR_TIMES_TWISTED_D, small(156328));

        let mut decaf_factor = hex!(
            "22d962fbeb24f7683bf68d722fa26aa0a1f1a7b8a5b8d54b64a2d780968c14ba839a66f4fd6eded260337bf6aa20ce529642ef0f45572736"
        );
        decaf_factor.reverse();
        assert_eq!(FieldElement::DECAF_FACTOR.to_bytes(), decaf_factor);
    }

    /// The affine conversions divide by Z, and zero has no inverse.
    #[test]
    fn invert_gives_the_inverse() {
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(1);
        let random = core::array::from_fn::<_, 16, _>(|_| random_bytes(&mut rng));

        for bytes in edge_values().iter().chain(&random) {
            let element = FieldElement::from_bytes(bytes);
            let inverse = element.invert();

            if integer(bytes) == U448::ZERO {
                assert_eq!(inverse, FieldElement::ZERO);
                assert!(bool::from(Field::invert(&element).is_none()));
            } else {
                assert_eq!(element * inverse, FieldElement::ONE);
                assert_eq!(Field::invert(&element).unwrap(), inverse);
            }
        }
    }

    /// The decoders of points use the square roots and the residue checks, and -1 is not a
    /// square because p = 3 mod 4.
    #[test]
    fn square_roots_of_squares_and_of_non_squares() {
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(2);
        let random = core::array::from_fn::<_, 16, _>(|_| random_bytes(&mut rng));

        for bytes in edge_values().iter().chain(&random) {
            let element = FieldElement::from_bytes(bytes);
            let square = element.square();

            assert!(bool::from(square.is_square()));
            assert_eq!(Field::sqrt(&square).unwrap().square(), square);

            let (inverse_root, is_residue) = square.inverse_square_root();
            let other = FieldElement::from_bytes(&random_bytes(&mut rng));
            let (ratio_root, ratio_is_square) = FieldElement::sqrt_ratio(&(square * other), &other);

            if integer(bytes) == U448::ZERO {
                assert_eq!(inverse_root, FieldElement::ZERO);
                assert!(!bool::from(is_residue));
                assert_eq!(ratio_root, FieldElement::ZERO);
                assert!(bool::from(ratio_is_square));
                continue;
            }

            assert!(bool::from(is_residue));
            assert_eq!(inverse_root.square() * square, FieldElement::ONE);
            assert!(bool::from(ratio_is_square));
            assert_eq!(ratio_root.square(), square);

            let non_square = -square;
            assert!(!bool::from(non_square.is_square()));
            assert!(bool::from(Field::sqrt(&non_square).is_none()));
            assert!(!bool::from(non_square.inverse_square_root().1));
            assert!(!bool::from(
                FieldElement::sqrt_ratio(&non_square, &FieldElement::ONE).1
            ));
        }
    }

    /// The isogeny formulas divide by 2.
    #[test]
    fn div_by_2_halves() {
        let mut rng = chacha20::ChaCha8Rng::seed_from_u64(3);
        let random = core::array::from_fn::<_, 16, _>(|_| random_bytes(&mut rng));

        for bytes in edge_values().iter().chain(&random) {
            let element = FieldElement::from_bytes(bytes);
            assert_eq!(element.div_by_2().double(), element);
        }
        let half = P.shr_vartime(1).wrapping_add(&U448::ONE);
        assert_eq!(FieldElement::ONE.div_by_2().to_bytes(), le_bytes(&half));
    }

    /// A select that takes only a part of the limbs mixes two values.
    #[test]
    fn select_takes_one_of_the_two_values() {
        let first = FieldElement::from_bytes(&[0xa5; 56]);
        let second = FieldElement::from_bytes(&[0x5a; 56]);

        let selected = FieldElement::conditional_select(&first, &second, Choice::from(0));
        assert_eq!(selected.to_bytes(), first.to_bytes());
        let selected = FieldElement::conditional_select(&first, &second, Choice::from(1));
        assert_eq!(selected.to_bytes(), second.to_bytes());
    }
}
