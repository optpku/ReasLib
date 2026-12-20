/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Data.EReal.SaddlePoint
import ReasLib.Data.EReal.WeightedExtrema
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Upper and lower saddle conjugates

For an extended-real coordinate bifunction, the affine tilt subtracts the
bifunction from the sum of the coordinate pairings. Taking the maximin and
minimax of this tilt gives the lower and upper saddle conjugates, respectively,
with the lower conjugate bounded above by the upper one.

At zero dual coordinates the conjugates are the negatives of the primal minimax
and maximin, respectively. Thus their agreement at zero implies primal minimax
equality. The lower conjugate of the inverse bifunction is the negative of the
upper conjugate at the swapped and negated dual coordinates.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

/-- The affine tilt of `K` by the coordinate pairings at `uStar` and `x`,
with the decision coordinate `xStar` supplied before the parameter `u`. -/
noncomputable def saddleConjugateTilt
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) → (Fin m → ℝ) → EReal :=
  fun xStar u => ((u ⬝ᵥ uStar + x ⬝ᵥ xStar : ℝ) : EReal) - K u xStar

/-- The upper saddle conjugate takes the infimum in `u` of the supremum in `xStar`
of the affine tilt. -/
noncomputable def upperSaddleConjugate
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) : EReal :=
  minimaxValue (saddleConjugateTilt K uStar x)

/-- The lower saddle conjugate takes the supremum in `xStar` of the infimum in `u`
of the affine tilt. -/
noncomputable def lowerSaddleConjugate
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) : EReal :=
  maximinValue (saddleConjugateTilt K uStar x)

/-- The maximin value of the affine tilt is the lower saddle conjugate. -/
theorem maximinValue_saddleConjugateTilt
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    maximinValue (saddleConjugateTilt K uStar x) = lowerSaddleConjugate K uStar x :=
  rfl

/-- The minimax value of the affine tilt is the upper saddle conjugate. -/
theorem minimaxValue_saddleConjugateTilt
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    minimaxValue (saddleConjugateTilt K uStar x) = upperSaddleConjugate K uStar x :=
  rfl

/-- For any extended-real coordinate kernel, its lower saddle conjugate is bounded above
by its upper saddle conjugate. -/
theorem lowerSaddleConjugate_le_upperSaddleConjugate
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    lowerSaddleConjugate K uStar x ≤ upperSaddleConjugate K uStar x :=
  maximinValue_le_minimaxValue (saddleConjugateTilt K uStar x) inferInstance inferInstance

private theorem saddleConjugateTilt_zero
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    saddleConjugateTilt K 0 0 = fun x u ↦ -K u x := by
  funext x u
  simp [saddleConjugateTilt]

/-- The lower saddle conjugate at the origin is the negative primal minimax. -/
theorem lowerSaddleConjugate_zero_eq_neg_minimaxValue
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    lowerSaddleConjugate K 0 0 = -minimaxValue K := by
  rw [lowerSaddleConjugate, saddleConjugateTilt_zero, maximinValue, minimaxValue]
  have hneg (x : Fin n → ℝ) : (⨅ u, -K u x) = -(⨆ u, K u x) :=
    (EReal.negOrderIso.map_iSup (fun u ↦ K u x)).symm
  simp_rw [hneg]
  exact (EReal.negOrderIso.map_iInf (fun x ↦ ⨆ u, K u x)).symm

/-- The upper saddle conjugate at the origin is the negative primal maximin. -/
theorem upperSaddleConjugate_zero_eq_neg_maximinValue
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    upperSaddleConjugate K 0 0 = -maximinValue K := by
  rw [upperSaddleConjugate, saddleConjugateTilt_zero, minimaxValue, maximinValue]
  have hneg (u : Fin m → ℝ) : (⨆ x, -K u x) = -(⨅ x, K u x) :=
    (EReal.negOrderIso.map_iInf (K u)).symm
  simp_rw [hneg]
  exact (EReal.negOrderIso.map_iSup (fun u ↦ ⨅ x, K u x)).symm

/-- Agreement of the saddle conjugates at the origin implies primal minimax equality. -/
theorem minimax_eq_maximin_of_zero_conjugates_eq
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hEq : lowerSaddleConjugate K 0 0 = upperSaddleConjugate K 0 0) :
    minimaxValue K = maximinValue K := by
  rw [lowerSaddleConjugate_zero_eq_neg_minimaxValue,
    upperSaddleConjugate_zero_eq_neg_maximinValue] at hEq
  exact neg_injective hEq

/-- Finiteness of the lower saddle conjugate at the origin implies finiteness of the minimax. -/
theorem minimax_finite_of_lowerSaddleConjugate_zero_finite
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hFinite : lowerSaddleConjugate K 0 0 ≠ ⊤ ∧ lowerSaddleConjugate K 0 0 ≠ ⊥) :
    minimaxValue K ≠ ⊤ ∧ minimaxValue K ≠ ⊥ := by
  rw [lowerSaddleConjugate_zero_eq_neg_minimaxValue] at hFinite
  exact ⟨fun h ↦ hFinite.2 (by simp [h]), fun h ↦ hFinite.1 (by simp [h])⟩

/-- The lower conjugate of the inverse kernel is the negative of the upper conjugate
at the swapped and negated dual coordinates. -/
theorem lowerSaddleConjugate_inverse
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin n → ℝ) (x : Fin m → ℝ) :
    lowerSaddleConjugate (bifunctionInverse K) uStar x = -upperSaddleConjugate K (-x) (-uStar) := by
  unfold lowerSaddleConjugate upperSaddleConjugate maximinValue minimaxValue
  rw [EReal.iSup_iInf_eq_neg_iInf_iSup_neg]
  apply congrArg Neg.neg
  refine iInf_congr fun v ↦ iSup_congr fun u ↦ ?_
  have hDot : v ⬝ᵥ (-x) + (-uStar) ⬝ᵥ u = -(u ⬝ᵥ uStar + x ⬝ᵥ v) := by
    simp only [dotProduct_neg, neg_dotProduct, neg_add_rev]
    rw [dotProduct_comm v x, dotProduct_comm uStar u]
  have hNeg := EReal.neg_add (x := ((u ⬝ᵥ uStar + x ⬝ᵥ v : ℝ) : EReal)) (y := K v u)
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  simpa only [saddleConjugateTilt, bifunctionInverse, hDot, sub_eq_add_neg, neg_neg,
    EReal.coe_neg] using hNeg

end Bifunction
