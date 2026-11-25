module

public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.StdSimplex
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import Mathlib.Analysis.InnerProductSpace.PiL2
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

namespace EuclideanSpace

open scoped Pointwise

variable {n : ℕ} [Nonempty (Fin n)]

/-- The coordinatewise maximum on a nonempty Euclidean coordinate space is the primal support
function of the standard simplex transported through `WithLp.toLp 2`. -/
theorem coordinatewiseMax_eq_support (y : EuclideanSpace ℝ (Fin n)) :
    (coordinatewiseMax y.ofLp : EReal) =
      SupportFunction.support_function_primal (WithLp.toLp 2 '' stdSimplex ℝ (Fin n)) y := by
  calc
    (coordinatewiseMax y.ofLp : EReal) =
        SupportFunction.support_function (stdSimplex ℝ (Fin n))
          (dotProductEquiv ℝ (Fin n) y.ofLp) :=
      coordinatewiseMax_eq_support_function_stdSimplex y.ofLp
    _ = SupportFunction.support_function_primal (WithLp.toLp 2 '' stdSimplex ℝ (Fin n)) y := by
      -- Rewrite both support functions as suprema over their defining pairing images.
      rw [SupportFunction.support_function_eq_sSup, SupportFunction.support_function_apply]
      -- The coordinate pairing agrees with the Euclidean inner product after transport.
      congr 1
      ext a
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨WithLp.toLp 2 z, ⟨z, hz, rfl⟩, ?_⟩
        change ((inner ℝ y (WithLp.toLp 2 z) : ℝ) : EReal) =
          (((dotProductEquiv ℝ (Fin n) y.ofLp) z : ℝ) : EReal)
        rw [show inner ℝ y (WithLp.toLp 2 z) = dotProduct y.ofLp z by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp y.ofLp z)]
        simp [dotProductEquiv]
      · rintro ⟨u, hu, rfl⟩
        rcases hu with ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        change (((dotProductEquiv ℝ (Fin n) y.ofLp) z : ℝ) : EReal) =
          ((inner ℝ y (WithLp.toLp 2 z) : ℝ) : EReal)
        rw [show inner ℝ y (WithLp.toLp 2 z) = dotProduct y.ofLp z by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp y.ofLp z)]
        simp [dotProductEquiv]

/-- Multiplying the coordinatewise maximum by any real scalar in `EReal` gives the
same function as pointwise scaling of the primal support function of the transported standard
simplex. -/
theorem smul_max_eq_support (lam : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam : EReal) * (coordinatewiseMax y.ofLp : EReal)) =
      (lam : EReal) •
        SupportFunction.support_function_primal (WithLp.toLp 2 '' stdSimplex ℝ (Fin n)) := by
  funext y
  -- Evaluate the pointwise scalar action and substitute the support-function identity.
  rw [Pi.smul_apply, coordinatewiseMax_eq_support]
  simp [smul_eq_mul]

end EuclideanSpace
