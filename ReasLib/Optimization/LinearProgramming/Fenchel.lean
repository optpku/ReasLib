/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Subdifferential.Supergradient
import Mathlib.Tactic.Linarith
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint

/-!
# Fenchel formulation of linear programming

Extended-real indicators encode the primal constraints `0 ≤ x` and
`a ≤ A x` in a minimization problem with cost `dotProduct c x`.
On the dual side, a multiplier `v` must satisfy `0 ≤ v` and
`A.coordinateAdjoint v ≤ c`, and its objective is `dotProduct v a`.
Infeasible inputs have value `⊤` in the primal and `⊥` in the dual.

The module also computes the coordinate subdifferential of the primal
cost term and the superdifferential of the concave constraint conjugate.
Their formulas combine coordinate bounds with equality of the relevant pairings.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

@[expose] public section

namespace LinearProgramming

variable {ι κ : Type*} [Fintype ι]

/-- The primal cost term is the real pairing with the cost vector `c` plus the extended
indicator of the nonnegative orthant. -/
noncomputable def fenchelPrimalTerm (c : ι → ℝ) (x : ι → ℝ) : EReal :=
  (dotProduct c x : ℝ) + extendedIndicator (Set.Ici 0) x

/-- The concave constraint term is the negative extended indicator of the upper ray at `a`. -/
noncomputable def fenchelConstraintTerm (a : κ → ℝ) (u : κ → ℝ) : EReal :=
  -extendedIndicator (Set.Ici a) u

/-- The Fenchel primal objective subtracts the constraint term evaluated at `A x` from the
cost term at `x`. -/
noncomputable def fenchelPrimalObjective (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c x : ι → ℝ) : EReal :=
  fenchelPrimalTerm c x - fenchelConstraintTerm a (A x)

/-- The primal value is the infimum of the Fenchel objective over all decision vectors.
Infeasible vectors have value positive infinity. -/
noncomputable def fenchelPrimalValue (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c : ι → ℝ) : EReal :=
  ⨅ x, fenchelPrimalObjective A a c x

/-- At a feasible decision vector, the Fenchel primal objective equals its real linear cost. -/
theorem fenchelPrimalObjective_of_feasible (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c x : ι → ℝ) (hx : 0 ≤ x) (hAx : a ≤ A x) :
    fenchelPrimalObjective A a c x = (dotProduct c x : ℝ) := by
  simp [fenchelPrimalObjective, fenchelPrimalTerm, fenchelConstraintTerm,
    extendedIndicator_of_mem (Set.mem_Ici.mpr hx),
    extendedIndicator_of_mem (Set.mem_Ici.mpr hAx)]

/-- Outside the primal feasibility set the Fenchel primal objective is positive infinity. -/
theorem fenchelPrimalObjective_of_infeasible (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c x : ι → ℝ) (h : ¬(0 ≤ x ∧ a ≤ A x)) :
    fenchelPrimalObjective A a c x = ⊤ := by
  by_cases hx : x ∈ Set.Ici 0
  · have hAx : A x ∉ Set.Ici a := fun hAx => h ⟨hx, hAx⟩
    simp [fenchelPrimalObjective, fenchelPrimalTerm, fenchelConstraintTerm,
      extendedIndicator_of_mem hx, extendedIndicator_of_not_mem hAx]
  · by_cases hAx : A x ∈ Set.Ici a
    · simp [fenchelPrimalObjective, fenchelPrimalTerm, fenchelConstraintTerm,
        extendedIndicator_of_not_mem hx, extendedIndicator_of_mem hAx]
    · simp [fenchelPrimalObjective, fenchelPrimalTerm, fenchelConstraintTerm,
        extendedIndicator_of_not_mem hx, extendedIndicator_of_not_mem hAx]

/-- The primal conjugate formula is the extended indicator of the lower ray at `c`. -/
noncomputable def fenchelPrimalConjugate (c p : ι → ℝ) : EReal :=
  extendedIndicator (Set.Iic c) p

variable [Fintype κ]

/-- The constraint conjugate formula pairs the multiplier `v` with `a` and subtracts the
extended indicator of the nonnegative orthant. -/
noncomputable def fenchelConstraintConjugate (a v : κ → ℝ) : EReal :=
  (dotProduct v a : ℝ) - extendedIndicator (Set.Ici 0) v

/-- The Fenchel dual objective subtracts the primal conjugate evaluated at the coordinate
adjoint applied to `v` from the constraint conjugate at `v`. -/
noncomputable def fenchelDualObjective (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) : EReal :=
  fenchelConstraintConjugate a v - fenchelPrimalConjugate c (A.coordinateAdjoint v)

/-- The dual value is the supremum of the Fenchel dual objective over all multipliers.
Infeasible multipliers have value negative infinity. -/
noncomputable def fenchelDualValue (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c : ι → ℝ) : EReal :=
  ⨆ v, fenchelDualObjective A a c v

/-- At a feasible multiplier, the Fenchel dual objective equals its real pairing with `a`. -/
theorem fenchelDualObjective_of_feasible (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) (hv : 0 ≤ v)
    (hAv : A.coordinateAdjoint v ≤ c) :
    fenchelDualObjective A a c v = (dotProduct v a : ℝ) := by
  simp [fenchelDualObjective, fenchelConstraintConjugate, fenchelPrimalConjugate,
    extendedIndicator_of_mem (Set.mem_Ici.mpr hv),
    extendedIndicator_of_mem (Set.mem_Iic.mpr hAv)]

/-- Outside the dual feasibility set the Fenchel dual objective is negative infinity. -/
theorem fenchelDualObjective_of_infeasible (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (a : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) (h : ¬(0 ≤ v ∧ A.coordinateAdjoint v ≤ c)) :
    fenchelDualObjective A a c v = ⊥ := by
  by_cases hv : v ∈ Set.Ici 0
  · have hAv : A.coordinateAdjoint v ∉ Set.Iic c := fun hAv => h ⟨hv, hAv⟩
    simp [fenchelDualObjective, fenchelPrimalConjugate, extendedIndicator_of_not_mem hAv]
  · simp [fenchelDualObjective, fenchelConstraintConjugate, extendedIndicator_of_not_mem hv]

/-- On the nonnegative orthant, the Fenchel primal term has subgradients bounded above by the
cost vector and the constraint conjugate has supergradients bounded below by `a`, with equality
of the corresponding pairings. Each differential is empty outside its orthant. The formulas
use the dot-product identification of slopes with coordinate vectors. -/
theorem fenchel_orthant_differentials {n m : ℕ}
    (a : Fin m → ℝ) (aStar : Fin n → ℝ)
    (x : Fin n → ℝ) (uStar : Fin m → ℝ) :
    (((dotProductEquiv ℝ (Fin n)) ⁻¹'
        subgradientInequalitySet (fenchelPrimalTerm aStar) x) =
      (open scoped Classical in if x ∈ Set.Ici (0 : Fin n → ℝ) then
        {xStar : Fin n → ℝ |
          (∀ i, xStar i ≤ aStar i) ∧ dotProduct xStar x = dotProduct aStar x}
      else
        ∅)) ∧
      (((dotProductEquiv ℝ (Fin m)) ⁻¹'
          ERealFunction.superdifferentialAt (fenchelConstraintConjugate a) uStar) =
        (open scoped Classical in if uStar ∈ Set.Ici (0 : Fin m → ℝ) then
          {u : Fin m → ℝ |
            (∀ i, a i ≤ u i) ∧ dotProduct uStar u = dotProduct uStar a}
        else
          ∅)) := by
  classical
  constructor
  · ext xStar
    by_cases hx : x ∈ Set.Ici (0 : Fin n → ℝ)
    · simp only [hx, ite_eq_left, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hsub
        change SatisfiesSubgradientInequality (fenchelPrimalTerm aStar) x
          (dotProductEquiv ℝ (Fin n) xStar) at hsub
        have hcoord : ∀ i, xStar i ≤ aStar i := by
          intro i
          let e : Fin n → ℝ := Pi.single i 1
          have hxe : x + e ∈ Set.Ici (0 : Fin n → ℝ) := by
            apply Set.mem_Ici.mpr
            intro j
            by_cases hji : j = i
            · subst j
              have hi : 0 ≤ x i := (Set.mem_Ici.mp hx) i
              simpa [e] using add_nonneg hi zero_le_one
            · simpa [e, hji] using (show 0 ≤ x j from (Set.mem_Ici.mp hx) j)
          have hi := hsub (x + e)
          simp only [fenchelPrimalTerm, extendedIndicator_of_mem hx,
            extendedIndicator_of_mem hxe, add_zero, dotProductEquiv_apply_apply,
            add_sub_cancel_left] at hi
          simp [e, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib] at hi
          have hireal :
              (∑ j, aStar j * x j) + xStar i ≤ (∑ j, aStar j * x j) + aStar i := by
            exact_mod_cast hi
          linarith
        refine ⟨hcoord, ?_⟩
        have hzero : (0 : Fin n → ℝ) ∈ Set.Ici (0 : Fin n → ℝ) :=
          Set.mem_Ici.mpr le_rfl
        have h0 := hsub 0
        simp only [fenchelPrimalTerm, extendedIndicator_of_mem hx,
          extendedIndicator_of_mem hzero, add_zero, dotProductEquiv_apply_apply,
          zero_sub, dotProduct] at h0
        have hle : dotProduct xStar x ≤ dotProduct aStar x := by
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord i) ((Set.mem_Ici.mp hx) i)
        apply le_antisymm hle
        have h0' :
            (((dotProduct aStar x - dotProduct xStar x : ℝ) : EReal)) ≤ (0 : EReal) := by
          simpa [dotProduct, EReal.coe_sub, sub_eq_add_neg, Finset.sum_neg_distrib] using h0
        have h0real :
            (∑ i, aStar i * x i) + -(∑ i, xStar i * x i) ≤ 0 := by
          exact_mod_cast h0'
        simpa [dotProduct] using (show (∑ i, aStar i * x i) ≤ ∑ i, xStar i * x i by
          linarith)
      · rintro ⟨hcoord, hdot⟩
        change SatisfiesSubgradientInequality (fenchelPrimalTerm aStar) x
          (dotProductEquiv ℝ (Fin n) xStar)
        intro z
        by_cases hz : z ∈ Set.Ici (0 : Fin n → ℝ)
        · have hre :
              dotProduct aStar x + dotProduct xStar (z - x) ≤ dotProduct aStar z := by
            have hsum : dotProduct xStar z ≤ dotProduct aStar z := by
              exact Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hcoord i) ((Set.mem_Ici.mp hz) i)
            rw [dotProduct_sub, hdot]
            linarith
          simpa [fenchelPrimalTerm,
            extendedIndicator_of_mem hx, extendedIndicator_of_mem hz,
            dotProductEquiv_apply_apply, dotProduct] using (show
              (((dotProduct aStar x + dotProduct xStar (z - x) : ℝ) : EReal) ≤
                ((dotProduct aStar z : ℝ) : EReal)) from EReal.coe_le_coe_iff.mpr hre)
        · simp [fenchelPrimalTerm, extendedIndicator_of_not_mem hz]
    · rw [ite_eq_right hx]
      simp only [Set.mem_preimage, Set.notMem_empty, iff_false]
      intro hsub
      change SatisfiesSubgradientInequality (fenchelPrimalTerm aStar) x
        (dotProductEquiv ℝ (Fin n) xStar) at hsub
      have h0 := hsub 0
      simp [fenchelPrimalTerm, extendedIndicator_of_not_mem hx] at h0
  · ext u
    by_cases huStar : uStar ∈ Set.Ici (0 : Fin m → ℝ)
    · simp only [huStar, ite_eq_left, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hsuper
        change ERealFunction.IsSupergradientAt (fenchelConstraintConjugate a) uStar
          (dotProductEquiv ℝ (Fin m) u) at hsuper
        have hcoord : ∀ i, a i ≤ u i := by
          intro i
          let e : Fin m → ℝ := Pi.single i 1
          have hue : uStar + e ∈ Set.Ici (0 : Fin m → ℝ) := by
            apply Set.mem_Ici.mpr
            intro j
            by_cases hji : j = i
            · subst j
              have hi : 0 ≤ uStar i := (Set.mem_Ici.mp huStar) i
              simpa [e] using add_nonneg hi zero_le_one
            · simpa [e, hji] using (show 0 ≤ uStar j from (Set.mem_Ici.mp huStar) j)
          have hi := hsuper (uStar + e)
          simp only [fenchelConstraintConjugate, extendedIndicator_of_mem huStar,
            extendedIndicator_of_mem hue, sub_zero, dotProductEquiv_apply_apply,
            add_sub_cancel_left] at hi
          simp [e, dotProduct, Pi.single_apply, add_mul, Finset.sum_add_distrib] at hi
          have hireal :
              (∑ j, uStar j * a j) + a i ≤ (∑ j, uStar j * a j) + u i := by
            exact_mod_cast hi
          linarith
        refine ⟨hcoord, ?_⟩
        have hzero : (0 : Fin m → ℝ) ∈ Set.Ici (0 : Fin m → ℝ) :=
          Set.mem_Ici.mpr le_rfl
        have h0 := hsuper 0
        simp only [fenchelConstraintConjugate, extendedIndicator_of_mem huStar,
          extendedIndicator_of_mem hzero, sub_zero, dotProductEquiv_apply_apply, zero_sub] at h0
        have hUpper : dotProduct uStar a ≤ dotProduct uStar u := by
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i) ((Set.mem_Ici.mp huStar) i)
        apply le_antisymm ?_ hUpper
        simp [dotProduct, Finset.sum_neg_distrib] at h0
        have h0real :
            0 ≤ (∑ i, uStar i * a i) + -(∑ i, u i * uStar i) := by
          exact_mod_cast h0
        rw [dotProduct_comm]
        simpa [dotProduct] using (show (∑ i, u i * uStar i) ≤ ∑ i, uStar i * a i by
          linarith)
      · rintro ⟨hcoord, hdot⟩
        change ERealFunction.IsSupergradientAt (fenchelConstraintConjugate a) uStar
          (dotProductEquiv ℝ (Fin m) u)
        intro z
        by_cases hz : z ∈ Set.Ici (0 : Fin m → ℝ)
        · have hsum : dotProduct z a ≤ dotProduct z u := by
            exact Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hcoord i) ((Set.mem_Ici.mp hz) i)
          have hre :
              dotProduct z a ≤ dotProduct uStar a + dotProduct u (z - uStar) := by
            rw [dotProduct_sub, dotProduct_comm u z, dotProduct_comm u uStar,
              hdot]
            linarith
          simpa [fenchelConstraintConjugate,
            extendedIndicator_of_mem huStar, extendedIndicator_of_mem hz,
            dotProductEquiv_apply_apply, dotProduct] using (show
              ((dotProduct z a : ℝ) : EReal) ≤
                (((dotProduct uStar a + dotProduct u (z - uStar) : ℝ) : EReal)) from
              EReal.coe_le_coe_iff.mpr hre)
        · simp [fenchelConstraintConjugate, extendedIndicator_of_not_mem hz]
    · rw [ite_eq_right huStar]
      simp only [Set.mem_preimage, Set.notMem_empty, iff_false]
      intro hsuper
      change ERealFunction.IsSupergradientAt (fenchelConstraintConjugate a) uStar
        (dotProductEquiv ℝ (Fin m) u) at hsuper
      have h0 := hsuper 0
      simp [fenchelConstraintConjugate, extendedIndicator_of_not_mem huStar] at h0

end LinearProgramming
