module

public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.StdSimplex
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Tactic

@[expose] public section
open Matrix
open scoped BigOperators
noncomputable section

/-- The canonical dot-product pairing with a constant vector equals the constant times the coordinate sum. -/
lemma dotProductEquiv_apply_const {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    ((dotProductEquiv ℝ (Fin n) y) (fun _ ↦ c) : ℝ) = c * ∑ i, y i := by
  -- Expand the dot product and factor the constant out of the finite sum.
  calc
    ((dotProductEquiv ℝ (Fin n) y) (fun _ ↦ c) : ℝ)
        = dotProduct y (fun _ ↦ c) := by
            simp [dotProductEquiv]
    _ = ∑ i, y i * c := by
          simp [dotProduct]
    _ = (∑ i, y i) * c := by
          rw [Finset.sum_mul]
    _ = c * ∑ i, y i := by
          ring

/-- The coordinatewise maximum is the support function of the standard simplex. -/
theorem coordinatewiseMax_eq_support_function_stdSimplex {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) :
    (coordinatewiseMax x : EReal) =
      SupportFunction.support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) x) := by
  obtain ⟨i0, hi0⟩ := Finite.exists_max x
  rw [SupportFunction.support_function_apply]
  apply le_antisymm
  · have hmax_le : (coordinatewiseMax x : EReal) ≤ x i0 := by
      -- The maximizing coordinate `i0` bounds the coordinatewise supremum from above.
      exact_mod_cast
        (show coordinatewiseMax x ≤ x i0 from by
          rw [coordinatewiseMax_eq_sup']
          exact Finset.sup'_le Finset.univ_nonempty x (fun i _ ↦ hi0 i))
    refine hmax_le.trans ?_
    -- Evaluate the support function at the simplex vertex selecting the maximizing coordinate.
    refine le_sSup ?_
    refine ⟨Pi.single i0 1, single_mem_stdSimplex ℝ i0, ?_⟩
    simp [dotProductEquiv]
  · apply sSup_le
    rintro _ ⟨z, hz, rfl⟩
    have hdot : dotProduct x z ≤ coordinatewiseMax x := by
      -- Every simplex point is a convex combination of the coordinates of `x`.
      calc
        dotProduct x z = ∑ i, x i * z i := by
          simp [dotProduct]
        _ ≤ ∑ i, coordinatewiseMax x * z i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (le_coordinatewiseMax x i) (hz.1 i)
        _ = coordinatewiseMax x * ∑ i, z i := by
          rw [Finset.mul_sum]
        _ = coordinatewiseMax x := by
          rw [hz.2, mul_one]
    have hdotE : ((dotProduct x z : ℝ) : EReal) ≤ (coordinatewiseMax x : EReal) := by
      exact_mod_cast hdot
    simpa [dotProductEquiv] using hdotE
