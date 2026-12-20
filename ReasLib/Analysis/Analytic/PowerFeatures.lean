/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Multiindex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Factoring analytic series in power features

Substituting generalized monomial features into a Taylor monomial combines
their real exponents by a weighted sum. The ordinary coordinates retain
their natural exponents and may have either sign.

If the grouped coefficients vanish below a proposed generalized divisor
and the admissible indices are covered by finitely many translated
orthants with summable shifted series, the divisor factors out on the
closed quadrant wherever the feature inputs lie in the open polydisc.
The quotient is a finite sum of residual monomials times analytic
functions of the feature inputs.
-/

public section

open scoped BigOperators

namespace ReasLib.PowerFeatures

/-- Pull back a Taylor multiindex along the generalized power features, and retain
the natural degrees on the ordinary coordinates, whose values may have either sign. -/
@[expose] noncomputable def monomialKey {G J O : Type*} [Fintype G]
    (powers : G → J → ℝ) (m : G ⊕ O → ℕ) : (J → ℝ) × (O → ℕ) :=
  (fun j ↦ ∑ g, (m (.inl g) : ℝ) * powers g j, fun o ↦ m (.inr o))

/-- The independent feature inputs are generalized
monomials in the quadrant variables and the unchanged ordinary coordinates. -/
@[expose] noncomputable def eval {G J O : Type*} [Fintype J]
    (powers : G → J → ℝ) (x : J → ℝ) (y : O → ℝ) : G ⊕ O → ℝ :=
  Sum.elim (fun g ↦ ∏ j, x j ^ powers g j) y

/-- Regrouping the exponents of a Taylor monomial
preserves evaluation on the closed quadrant and the signed ordinary space. -/
lemma prod_eval_pow_eq {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    {x : J → ℝ} (hx : 0 ≤ x) (y : O → ℝ) (m : G ⊕ O → ℕ) :
    (∏ i, eval powers x y i ^ m i) =
      (∏ j, x j ^ (monomialKey powers m).1 j) *
        ∏ o, y o ^ (monomialKey powers m).2 o := by
  -- Group generalized factors by base coordinate; ordinary factors are untouched.
  simp only [Fintype.prod_sum_type, eval, Sum.elim_inl, Sum.elim_inr, monomialKey]
  refine congrArg (· * ∏ o, y o ^ m (.inr o)) ?_
  calc
    _ = ∏ g, ∏ j, (x j ^ powers g j) ^ m (.inl g) :=
      Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_pow _ _ _).symm
    _ = ∏ j, ∏ g, (x j ^ powers g j) ^ m (.inl g) := Finset.prod_comm
    _ = _ := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_sum_of_nonneg (hx j) (fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hPowers g j))]
      exact Finset.prod_congr rfl fun g _ ↦
        ((congrArg (fun exponent : ℝ ↦ x j ^ exponent) (mul_comm _ _)).trans
          (Real.rpow_mul_natCast (hx j) _ _)).symm

/-- If the grouped support of a mixed analytic series
dominates a generalized divisor, factor it out into finitely many residual
monomials with analytic coefficients. The ordinary powers stay signed. -/
lemma exists_finite_monomial_quotient {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {ρ : G ⊕ O → ℝ} (hρ : ∀ i, 0 < ρ i) {powers : G → J → ℝ}
    (hPowers : ∀ g j, 0 ≤ powers g j) {β : J → ℝ} (hβ : 0 ≤ β)
    (coeff : (G ⊕ O → ℕ) → ℝ) (hs : Summable fun m ↦ |coeff m| * ∏ i, ρ i ^ m i)
    (hZero : ∀ e : (J → ℝ) × (O → ℕ), ¬ β ≤ e.1 →
      (∑' m : {m // monomialKey powers m = e}, coeff m.val) = 0)
    (shifts : Finset (G ⊕ O → ℕ))
    (hCover : ∀ m, β ≤ (monomialKey powers m).1 ↔ ∃ s ∈ shifts, s ≤ m)
    (hShiftSum : ∀ s ∈ shifts, Summable fun m ↦ |coeff (m + s)| * ∏ i, ρ i ^ m i) :
    ∃ quotient : (G ⊕ O → ℕ) → (G ⊕ O → ℝ) → ℝ,
      (∀ s ∈ shifts, AnalyticOnNhd ℝ (quotient s) {z | ∀ i, |z i| < ρ i}) ∧
      ∀ x : J → ℝ, ∀ y : O → ℝ, 0 ≤ x → (∀ i, |eval powers x y i| < ρ i) →
        (∑' m, coeff m * ∏ i, eval powers x y i ^ m i) =
        (∏ j, x j ^ β j) * ∑ s ∈ shifts,
          (∏ j, x j ^ ((monomialKey powers s).1 j - β j)) *
          (∏ o, y o ^ s (.inr o)) * quotient s (eval powers x y) := by
  let key := monomialKey powers (O := O)
  let allowed : Set ((J → ℝ) × (O → ℕ)) := {e | β ≤ e.1}
  obtain ⟨quotient, hAnalytic, hExpand⟩ := ReasLib.MultiindexSeries.exists_finite_orthant_expansion hρ coeff
    (key ⁻¹' allowed) shifts (fun m hm ↦ (hCover m).mp hm) hShiftSum
  refine ⟨quotient, hAnalytic, fun x y hx hInside ↦ ?_⟩
  let z := eval powers x y
  let weight (e : (J → ℝ) × (O → ℕ)) := (∏ j, x j ^ e.1 j) * ∏ o, y o ^ e.2 o
  have hWeight (m : G ⊕ O → ℕ) : (∏ i, z i ^ m i) = weight (key m) :=
    prod_eval_pow_eq hPowers hx y m
  have hSum : Summable (fun m ↦ coeff m * weight (key m)) :=
    (ReasLib.MultiindexSeries.summable_norm_eval (fun i ↦ (hInside i).le) hs).of_norm.congr
      (fun m ↦ congrArg (coeff m * ·) (hWeight m))
  -- Delete whole inadmissible fibers before applying the analytic orthant expansion.
  have hRestrict : (∑' m, coeff m * ∏ i, z i ^ m i) =
      ∑' m, (key ⁻¹' allowed).indicator coeff m * ∏ i, z i ^ m i := by
    simp only [hWeight]
    exact (tsum_indicator_preimage_mul_eq_of_tsum_fiber_eq_zero key coeff weight allowed hSum hZero).symm
  calc
    _ = ∑' m, (key ⁻¹' allowed).indicator coeff m * ∏ i, z i ^ m i := hRestrict
    _ = ∑ s ∈ shifts, (∏ i, z i ^ s i) * quotient s z := hExpand z hInside
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      -- Split the generalized exponent additively, without dividing on zero faces.
      have hLe : β ≤ (key s).1 := (hCover s).mpr ⟨s, hs, le_rfl⟩
      have hFactor : (∏ j, x j ^ (key s).1 j) =
          (∏ j, x j ^ β j) * ∏ j, x j ^ ((key s).1 j - β j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_add_of_nonneg (hx j) (hβ j) (sub_nonneg.mpr (hLe j)), add_sub_cancel]
      rw [hWeight]
      calc
        _ = ((∏ j, x j ^ (key s).1 j) * ∏ o, y o ^ s (.inr o)) * quotient s z := rfl
        _ = _ := by
          rw [hFactor]
          simp only [mul_assoc, key, z]

end ReasLib.PowerFeatures
