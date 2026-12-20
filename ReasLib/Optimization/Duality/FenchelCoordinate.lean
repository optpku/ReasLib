/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
public import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.Conjugate.Concave
import ReasLib.Data.EReal.Infimum.Separable
import ReasLib.Data.EReal.RealTranslation
import Mathlib.Tactic.NormNum

/-!
# Fenchel weak duality in real coordinates

For a proper convex function and a proper concave function, the infimum of
their difference on the common effective domain bounds the supremum of the
concave conjugate minus the convex conjugate. The same dual objective is the
concave conjugate of the negative translated primal value function.

A one-dimensional counterexample shows that properness alone does not give
the corresponding lower bound using the difference of two convex conjugates.
-/

open scoped Pointwise Matrix

namespace ERealConvex

/-- The constant-zero function `f ≡ 0` used in the one-dimensional
counterexample. -/
private noncomputable def zeroCounterexample : (Fin 1 → ℝ) → EReal :=
  fun _ => 0

open Classical in
/-- The step function `g(0) = 0`, `g(x) = 1` for `x ≠ 0` used in the
one-dimensional counterexample. -/
private noncomputable def stepCounterexample : (Fin 1 → ℝ) → EReal :=
  fun x => if x 0 = 0 then 0 else 1

/-- The counterexample function `f ≡ 0` is proper. -/
private lemma zeroCounterexample_proper :
    IsProperExtendedRealFunction zeroCounterexample := by
  rw [isProperExtendedRealFunction_iff]
  constructor
  · intro x
    -- The constant-zero function never takes the value `⊥`.
    simp [zeroCounterexample]
  · -- The same point also witnesses that `f` is finite somewhere.
    refine ⟨0, mem_effective_domain.mpr ?_⟩
    rw [lt_top_iff_ne_top]
    simp [zeroCounterexample]

/-- The step-function counterexample `g` is proper. -/
private lemma stepCounterexample_proper :
    IsProperExtendedRealFunction stepCounterexample := by
  rw [isProperExtendedRealFunction_iff]
  constructor
  · intro x
    -- Each value of `g` is either `0` or `1`, so `g` never hits `⊥`.
    by_cases hx : x 0 = 0
    · simp [stepCounterexample, hx]
    · simp [stepCounterexample, hx]
      simpa using (EReal.coe_ne_bot (1 : ℝ))
  · -- Evaluating at the origin shows that `g` is finite somewhere.
    refine ⟨0, mem_effective_domain.mpr ?_⟩
    rw [lt_top_iff_ne_top]
    simp [stepCounterexample]

/-- For the counterexample pair, the primal infimum is at most `-1`. -/
private lemma counterexamplePrimal_le_neg_one :
    iInf
        (fun x =>
          zeroCounterexample x -
            stepCounterexample x) ≤
      (-1 : EReal) := by
  -- Evaluating the infimum at the point `x = 1` already gives the value `-1`.
  have h :=
    iInf_le
      (fun x : Fin 1 → ℝ =>
        zeroCounterexample x -
          stepCounterexample x)
      (fun _ => (1 : ℝ))
  simpa [zeroCounterexample,
    stepCounterexample] using h

/-- Every primal objective value of the counterexample pair is bounded
below by `-1`. -/
private lemma counterexampleDifference_ge_neg_one
    (x : Fin 1 → ℝ) :
    (-1 : EReal) ≤
      zeroCounterexample x -
        stepCounterexample x := by
  -- The counterexample objective is `0` at the origin and `-1` elsewhere.
  by_cases hx : x 0 = 0
  · simp [zeroCounterexample, stepCounterexample, hx]
  · simp [zeroCounterexample, stepCounterexample, hx]

/-- For the counterexample pair, the primal infimum is exactly `-1`. -/
private lemma counterexamplePrimal_eq_neg_one :
    iInf
        (fun x =>
          zeroCounterexample x -
            stepCounterexample x) =
      (-1 : EReal) := by
  apply le_antisymm
  · -- The point `x = 1` already realizes the value `-1`.
    exact counterexamplePrimal_le_neg_one
  · -- No value of the primal objective can fall below `-1`.
    refine le_iInf ?_
    intro x
    exact counterexampleDifference_ge_neg_one x

/-- The conjugate of the constant-zero counterexample at `x⋆ = 0`
vanishes. -/
private lemma conjugate_zeroCounterexample_zero :
    ERealConvex.fenchelConjugate zeroCounterexample 0 = 0 := by
  rw [fenchelConjugate_zero_eq_neg_iInf]
  simp [zeroCounterexample]

/-- The conjugate of the step-function counterexample at `x⋆ = 0`
also vanishes. -/
private lemma conjugate_stepCounterexample_zero :
    ERealConvex.fenchelConjugate stepCounterexample 0 = 0 := by
  apply fenchelConjugate_zero_of_nonneg_zero
  · intro x
    by_cases hx : x 0 = 0 <;> simp [stepCounterexample, hx]
  · simp [stepCounterexample]

/-- The dual supremum for the counterexample pair is at least `0`. -/
private lemma counterexampleDual_ge_zero :
    (0 : EReal) ≤
      ⨆ xStar : Fin 1 → ℝ,
        ERealConvex.fenchelConjugate stepCounterexample xStar -
          ERealConvex.fenchelConjugate zeroCounterexample xStar := by
  -- Evaluating the dual objective at `x⋆ = 0` already gives the lower bound `0`.
  have h0 :
      (0 : EReal) ≤
        ERealConvex.fenchelConjugate stepCounterexample 0 -
          ERealConvex.fenchelConjugate zeroCounterexample 0 := by
    simp [conjugate_stepCounterexample_zero,
      conjugate_zeroCounterexample_zero]
  exact le_trans h0
    (le_iSup
      (fun xStar : Fin 1 → ℝ =>
        ERealConvex.fenchelConjugate stepCounterexample xStar -
          ERealConvex.fenchelConjugate zeroCounterexample xStar)
      0)

/-- The counterexample primal value is strictly smaller than the
advertised dual bound. -/
private lemma counterexamplePrimal_lt_dual :
    iInf
        (fun x =>
          zeroCounterexample x -
            stepCounterexample x) <
      ⨆ xStar : Fin 1 → ℝ,
        ERealConvex.fenchelConjugate stepCounterexample xStar -
          ERealConvex.fenchelConjugate zeroCounterexample xStar := by
  -- Identify the primal infimum explicitly, then compare it with the dual lower bound `0`.
  calc
    iInf
        (fun x =>
          zeroCounterexample x -
            stepCounterexample x)
        = (-1 : EReal) := counterexamplePrimal_eq_neg_one
    _ < (0 : EReal) := by
      norm_num
    _ ≤
        ⨆ xStar : Fin 1 → ℝ,
          ERealConvex.fenchelConjugate stepCounterexample xStar -
            ERealConvex.fenchelConjugate zeroCounterexample xStar :=
      counterexampleDual_ge_zero

/-- For the zero and step functions the conjugate-difference supremum exceeds the primal infimum. -/
private lemma counterexample_not_dual_le_primal :
    ¬
      (iInf
          (fun x =>
            zeroCounterexample x -
              stepCounterexample x) ≥
        ⨆ xStar : Fin 1 → ℝ,
          ERealConvex.fenchelConjugate stepCounterexample xStar -
            ERealConvex.fenchelConjugate zeroCounterexample xStar) := by
  intro hLowerBound
  -- The strengthened strict counterexample leaves no room for the advertised non-strict bound.
  exact
    (not_le_of_gt counterexamplePrimal_lt_dual) hLowerBound

/-- There are two proper extended-real-valued functions on the real line for which the
supremum of the difference of their Fenchel conjugates exceeds the infimum of their
pointwise difference. -/
public lemma exists_proper_conjugate_difference_counterexample :
    ∃ f g : (Fin 1 → ℝ) → EReal,
      IsProperExtendedRealFunction f ∧
      IsProperExtendedRealFunction g ∧
      ¬
        (iInf (fun x => f x - g x) ≥
          ⨆ xStar : Fin 1 → ℝ, ERealConvex.fenchelConjugate g xStar - ERealConvex.fenchelConjugate f xStar) := by
  -- Package the explicit counterexample so later repair work can cite a single existential fact.
  refine ⟨zeroCounterexample, stepCounterexample,
    zeroCounterexample_proper, stepCounterexample_proper,
    ?_⟩
  -- The previously proved refutation applies verbatim to these witnesses.
  simpa using counterexample_not_dual_le_primal

/-- The difference of two Fenchel conjugates need not give a dual lower bound for the
infimum of the original function difference on the real line under mere properness. -/
private lemma not_universal_conjugate_difference_bound_fin_one :
    ¬
      (∀ f g : (Fin 1 → ℝ) → EReal, IsProperExtendedRealFunction f → IsProperExtendedRealFunction g →
        iInf (fun x => f x - g x) ≥
          ⨆ xStar : Fin 1 → ℝ, ERealConvex.fenchelConjugate g xStar - ERealConvex.fenchelConjugate f xStar) := by
  intro hUniversal
  obtain ⟨f, g, hf, hg, hNotBound⟩ := exists_proper_conjugate_difference_counterexample
  exact hNotBound (hUniversal f g hf hg)

/-- Mere properness of two extended-real-valued functions does not give a universal
weak-duality bound comparing the supremum of the difference of their Fenchel conjugates
with the infimum of their pointwise difference. -/
public lemma not_universal_proper_conjugate_difference_bound :
    ¬
      (∀ {n : ℕ} (f g : (Fin n → ℝ) → EReal), IsProperExtendedRealFunction f → IsProperExtendedRealFunction g →
        iInf (fun x => f x - g x) ≥
          ⨆ xStar : Fin n → ℝ, ERealConvex.fenchelConjugate g xStar - ERealConvex.fenchelConjugate f xStar) := by
  intro hUniversal
  exact not_universal_conjugate_difference_bound_fin_one (hUniversal (n := 1))

/-- Membership in the common effective domain forces `f x` and `g x`
to be finite on the appropriate sides needed for the `EReal` rearrangements. -/
private lemma ne_endpoints_of_mem_common_effectiveDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)))
    {x : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z))) :
    f x ≠ (⊤ : EReal) ∧ g x ≠ (⊤ : EReal) ∧ g x ≠ (⊥ : EReal) := by
  have _hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  -- Extract the `⊤`-exclusion for `f` from the effective-domain hypothesis.
  have hfx_ne_top : f x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hx.1
  -- Properness of `-g` rules out `-g x = ⊥`, hence `g x ≠ ⊤`.
  have hgx_ne_top : g x ≠ (⊤ : EReal) := by
    have hneg_ne_bot : -(g x) ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    simpa using hneg_ne_bot
  -- Membership in the effective domain of `-g` rules out `-g x = ⊤`, hence `g x ≠ ⊥`.
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := by
    have hneg_ne_top : -(g x) ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top
        (S := (Set.univ : Set (Fin n → ℝ))) (f := fun z => -(g z)) hx.2
    simpa using hneg_ne_top
  exact ⟨hfx_ne_top, hgx_ne_top, hgx_ne_bot⟩

/-- Applying Fenchel's inequality to `-g` at `-xStar` yields the
textbook rearrangement `g x - (-g)⋆(-xStar) ≤ ⟪x, xStar⟫`. -/
private lemma sub_negConjugate_le_dotProduct {n : ℕ}
    {g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)))
    {x xStar : Fin n → ℝ}
    (hgx_ne_top : g x ≠ (⊤ : EReal))
    (hgx_ne_bot : g x ≠ (⊥ : EReal)) :
    g x - ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) ≤
      (((dotProduct x xStar : ℝ) : EReal)) := by
  -- Apply Fenchel's inequality to the convex function `-g` with dual vector `-xStar`.
  have hFenchelNeg :
      (((dotProduct x (-xStar) : ℝ) : EReal)) ≤
        -(g x) + ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) :=
    (fenchelYoung_and_eq_iff_subgradient (fun z => -(g z)) hg x (-xStar)).1
  -- Translate finiteness of `g x` into the side conditions needed for `EReal` subtraction.
  have hnegG_ne_bot : -(g x) ≠ (⊥ : EReal) := by
    simpa using hgx_ne_top
  have hnegG_ne_top : -(g x) ≠ (⊤ : EReal) := by
    simpa using hgx_ne_bot
  -- Rewrite the Fenchel inequality so the dot product appears on the right.
  have hMinusDot_le_negG_sub_negConj :
      -((((dotProduct x xStar : ℝ) : EReal))) ≤
        -(g x) - (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar))) := by
    simpa [sub_eq_add_neg, dotProduct_neg, neg_dotProduct, add_assoc, add_left_comm, add_comm]
      using hFenchelNeg
  have hMinusDot_add_negConj_le_negG :
      -((((dotProduct x xStar : ℝ) : EReal))) +
          (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar))) ≤
        -(g x) :=
    (EReal.le_sub_iff_add_le (Or.inr hnegG_ne_bot) (Or.inr hnegG_ne_top)).1
      hMinusDot_le_negG_sub_negConj
  -- Negating the inequality recovers the desired upper bound for `g x`.
  have hg_le_dot_add_conj :
      g x ≤
        (((dotProduct x xStar : ℝ) : EReal)) +
          ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) := by
    have hnegated :
        -(-(g x)) ≤
          -( -((((dotProduct x xStar : ℝ) : EReal))) +
            (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar)))) :=
      EReal.neg_le_neg_iff.2 hMinusDot_add_negConj_le_negG
    have hrewrite :
        -( -((((dotProduct x xStar : ℝ) : EReal))) +
            (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar)))) =
          (((dotProduct x xStar : ℝ) : EReal)) +
            ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) := by
      calc
        -( -((((dotProduct x xStar : ℝ) : EReal))) +
            (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar)))) =
            -(-((((dotProduct x xStar : ℝ) : EReal)))) -
              (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar))) := by
                exact EReal.neg_add (Or.inl (by simp)) (Or.inl (by simp))
        _ = (((dotProduct x xStar : ℝ) : EReal)) +
              ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) := by
                simp [sub_eq_add_neg]
    simpa [hrewrite] using hnegated
  exact
    (EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).2
      hg_le_dot_add_conj

/-- Fenchel's inequality for `f` and `-g` gives the pointwise dual
lower bound on the common effective domain. -/
private lemma dualTerm_le_sub_of_mem_common_effectiveDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)))
    {x xStar : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z))) :
    (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar))) - ERealConvex.fenchelConjugate f xStar ≤
      f x - g x := by
  -- First collect the finiteness information needed for the `EReal` subtraction identities.
  rcases ne_endpoints_of_mem_common_effectiveDomain hf hg hx with
    ⟨hfx_ne_top, hgx_ne_top, hgx_ne_bot⟩
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hfStar_ne_bot : ERealConvex.fenchelConjugate f xStar ≠ (⊥ : EReal) := by
    have hfProper : IsProperExtendedRealFunction f := by
      refine ⟨fun z => hf.2.2 z (Set.mem_univ z), ?_⟩
      obtain ⟨z, r, hz⟩ := properConvexFunctionOn_exists_finite_point hf
      exact ⟨z, mem_effective_domain.mpr (by rw [hz]; exact EReal.coe_lt_top r)⟩
    rw [fenchelConjugate_eq_conjugate_function]
    exact conjugate_function_ne_bot_of_proper f hfProper _
  -- Fenchel's inequality for `f` is the first half of the textbook estimate.
  have hFenchelF :
      (((dotProduct x xStar : ℝ) : EReal)) ≤ f x + ERealConvex.fenchelConjugate f xStar :=
    (fenchelYoung_and_eq_iff_subgradient f hf x xStar).1
  have hDotSub_le_fx :
      (((dotProduct x xStar : ℝ) : EReal)) - ERealConvex.fenchelConjugate f xStar ≤ f x := by
    exact
      (EReal.sub_le_iff_le_add (Or.inl hfStar_ne_bot) (Or.inr hfx_ne_bot)).2 hFenchelF
  -- A dedicated helper packages the `-g` Fenchel step into the textbook pointwise estimate.
  have hgSub_le_dot :
      g x - ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar) ≤
        (((dotProduct x xStar : ℝ) : EReal)) :=
    sub_negConjugate_le_dotProduct
      (hg := hg) (x := x) (xStar := xStar) hgx_ne_top hgx_ne_bot
  -- Subtract `f^*(xStar)` and then move `g x` to the right to reach the desired form.
  have hSubtractConjugate :
      (g x - ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar)) - ERealConvex.fenchelConjugate f xStar ≤
        (((dotProduct x xStar : ℝ) : EReal)) - ERealConvex.fenchelConjugate f xStar :=
    by
      have hadd :=
        add_le_add_right hgSub_le_dot (-(ERealConvex.fenchelConjugate f xStar))
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hadd
  have hAdd_le_fx :
      (g x - ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar)) - ERealConvex.fenchelConjugate f xStar ≤
        f x :=
    le_trans hSubtractConjugate hDotSub_le_fx
  exact
    (EReal.le_sub_iff_add_le (Or.inl hgx_ne_bot) (Or.inl hgx_ne_top)).2
      (by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hAdd_le_fx)

open Classical in
/-- The pointwise dual lower bound extends to the guarded primal
objective by taking the out-of-domain branch to be `⊤`. -/
private lemma dualTerm_le_guardedDifference {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)))
    (x xStar : Fin n → ℝ) :
    (-(ERealConvex.fenchelConjugate (fun z => -(g z)) (-xStar))) - ERealConvex.fenchelConjugate f xStar ≤
      if x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)) then
        f x - g x
      else
        (⊤ : EReal) := by
  -- Split on the guard exactly as in the textbook passage from a pointwise inequality to an
  -- unrestricted infimum with `⊤` outside the common effective domain.
  by_cases hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z))
  · simpa [hx] using
      dualTerm_le_sub_of_mem_common_effectiveDomain
        (hf := hf) (hg := hg) (x := x) (xStar := xStar) hx
  · simp [hx]

open Classical in
/-- For proper convex `f` and proper concave `g` on a finite real coordinate space,
the supremum of the concave conjugate of `g` minus the convex conjugate of `f`
is bounded above by the infimum of `f - g` on their common effective domain.
The concave conjugate is evaluated as the negative conjugate of `-g` at the negative slope. -/
public lemma fenchel_weak_duality {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun x => -(g x))) :
    iInf
        (fun x =>
          if x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun x => -(g x)) then
            f x - g x
          else
            (⊤ : EReal)) ≥
      ⨆ xStar : Fin n → ℝ,
        (-(ERealConvex.fenchelConjugate (fun x => -(g x)) (-xStar))) - ERealConvex.fenchelConjugate f xStar := by
  refine le_iInf ?_
  intro x
  refine iSup_le ?_
  intro xStar
  -- The guarded helper is exactly the pointwise estimate needed for the `iSup`/`iInf` finish.
  exact dualTerm_le_guardedDifference
    (hf := hf) (hg := hg) x xStar

/-- Value of the difference objective when the second function is translated by `u`. -/
@[expose] public noncomputable def translatedDifferenceValue {X : Type*} [Add X]
    (f g : X → EReal) (u : X) : EReal :=
  ⨅ x, f x - g (x + u)

/-- The Fenchel dual objective for a convex primal function and a concave comparison function. -/
@[expose] public noncomputable def fenchelDualObjective {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) (p : Fin n → ℝ) : EReal :=
  concaveConjugate g p - fenchelConjugate f p

/-- The concave conjugate of the negative translated difference value is the Fenchel
dual objective for a proper convex function and a proper concave function. -/
public theorem fenchelDualObjective_eq_concaveConjugate_neg_translatedDifference {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f)
    (hg : ProperConvexFunctionOn Set.univ (fun x => -g x)) (p : Fin n → ℝ) :
    fenchelDualObjective f g p =
      concaveConjugate (fun u => -translatedDifferenceValue f g u) p := by
  unfold fenchelDualObjective translatedDifferenceValue
  let F := fun v : Fin n → ℝ => ((v ⬝ᵥ p : ℝ) : EReal) - g v
  let G := fun x : Fin n → ℝ => f x - ((x ⬝ᵥ p : ℝ) : EReal)
  have hF : ∃ v, F v < ⊤ := by
    obtain ⟨v, r, hv⟩ := properConvexFunctionOn_exists_finite_point hg
    exact ⟨v, by simp [F, sub_eq_add_neg, hv, ← EReal.coe_add]⟩
  have hG : ∃ x, G x < ⊤ := by
    obtain ⟨x, r, hx⟩ := properConvexFunctionOn_exists_finite_point hf
    exact ⟨x, by simp [G, hx, ← EReal.coe_sub]⟩
  let e : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun q => (q.2 + q.1, q.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := by intro q; ext i <;> simp
      right_inv := by intro q; ext i <;> simp }
  rw [fenchelConjugate_eq_neg_iInf, sub_eq_add_neg, neg_neg]
  change iInf F + iInf G = ⨅ u : Fin n → ℝ, ((u ⬝ᵥ p : ℝ) : EReal) + - -(⨅ x, f x - g (x + u))
  simp only [neg_neg, EReal.real_add_iInf]
  rw [← EReal.iInf_prod_add_of_exists_lt_top F G hF hG]
  symm
  calc
    _ = ⨅ q : (Fin n → ℝ) × (Fin n → ℝ),
        ((q.1 ⬝ᵥ p : ℝ) : EReal) + (f q.2 - g (q.2 + q.1)) := by rw [iInf_prod']
    _ = _ := by
      refine Equiv.iInf_congr e ?_
      rintro ⟨u, x⟩
      symm
      change ((u ⬝ᵥ p : ℝ) : EReal) + (f x - g (x + u)) =
        (((x + u) ⬝ᵥ p : ℝ) - g (x + u)) + (f x - ((x ⬝ᵥ p : ℝ) : EReal))
      have h : ((u ⬝ᵥ p : ℝ) : EReal) =
          (((x + u) ⬝ᵥ p : ℝ) : EReal) - ((x ⬝ᵥ p : ℝ) : EReal) := by
        rw [← EReal.coe_sub, add_dotProduct, add_sub_cancel_left]
      rw [h]
      simp only [sub_eq_add_neg]
      ac_rfl

end ERealConvex
