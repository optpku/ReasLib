/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Int

/-! # Differents and root discriminants of number fields -/

@[expose] public noncomputable section

open Ideal Fintype Module

namespace NumberField
open scoped _root_.Algebra Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

lemma differentIdeal_eq_span_of_dvd K {A} [Field K] [NumberField K] [Algebra K L] [CommRing A]
  [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞
  L)] [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L} (hx :
  K[x.val] = ⊤) (f : A[X]) (hf : Polynomial.aeval x f = 0) (e : Polynomial.aeval x f.derivative =
  y) (h : span {y} ∣ differentIdeal A _) : differentIdeal A _ = span {y} ∧ A[x] = ⊤ := by
  obtain ⟨⟨⟩, C⟩ := minpoly.isIntegrallyClosed_dvd (.of_finite ..) hf,
    (conductor_mul_differentIdeal A K L x hx).dvd
  have t H := ((C.trans H).trans h).antisymm
  rw [h.antisymm] <;>
    simp_all [← conductor_eq_top_iff_adjoin_eq_top, differentIdeal_ne_bot, ← e, mul_mem_right]

/-- If x generates the different of the ring of integers of a number field L over ℤ, then x ≠ 0. -/
lemma ne_zero_of_differentIdeal_eq_span : differentIdeal ℤ _ = span {x} →
  x ≠ 0 := by aesop (add simp differentIdeal_ne_bot)

/-- The number of infinite places of the number field K. -/
noncomputable abbrev numInfPlaces := card (InfinitePlace K)

/-- The degree over ℚ of a totally complex number field is twice its number of infinite places. -/
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K := by simp +arith [← InfinitePlace.sum_mult_eq]

omit [IsTotallyComplex K] in
lemma rootDiscr_pos : 0 < rootDiscr K := by
  rw [rootDiscr_def]
  exact Real.rpow_pos_of_pos (by simp [discr_ne_zero]) _

lemma abs_discr_eq_rootDiscr_pow : (|discr K| : ℝ) = (rootDiscr K ^ numInfPlaces K) ^ 2 := by
  simp [← pow_mul', finrank_eq_two_mul_card_infinitePlace, rootDiscr_def,
    Real.rpow_inv_natCast_pow, -Nat.cast_mul]

/-- An ideal P of the integers of a number field L whose square contains a rational prime
divides the different of L over ℚ. -/
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p} [Fact (Nat.Prime p)] (h : ↑p ∈ P ^ 2) :
    P ∣ differentIdeal ℤ _ := by
  simpa [NeZero.ne, Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, h] using
    pow_sub_one_dvd_differentIdeal ℤ (p := span {↑p}) P 2

end NumberField

end
