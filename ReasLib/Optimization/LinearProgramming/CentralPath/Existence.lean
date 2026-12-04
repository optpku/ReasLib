module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.LinearProgramming.CentralPath
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import ReasLib.Optimization.LinearProgramming.PrimalBarrier

/-!
# Existence of linear-programming central-path points

Strict primal–dual feasibility gives a central-path point for every positive
barrier parameter `τ`. The primal logarithmic-barrier minimizer has reduced cost
in the range of the transposed constraint matrix, giving a dual multiplier and
positive slacks with `xᵢ * sᵢ = τ`. If the transpose is injective, existence of
a unique point for each positive parameter is equivalent to strict feasibility.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace LinearProgramming

variable {n m : ℕ}

/-- If every positive `τ` admits a unique
`τ`-central-path point, then specializing to `τ = 1` already yields a strictly feasible point. -/
private lemma strictlyFeasibleSet_nonempty_of_forall_existsUniqueCentral
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    (∀ τ : ℝ, 0 < τ → ∃! point : PrimalDual.State n m, IsCentralPathPoint A b c τ point) →
      (strictlyFeasibleSet A b c).Nonempty := by
  intro hCentral
  -- The `τ = 1` witness is automatically strictly feasible.
  rcases hCentral 1 zero_lt_one with ⟨point, hPoint, _⟩
  exact ⟨point, hPoint.1⟩

/-- A vector orthogonal to every feasible direction
`d` with `A.mulVec d = 0` lies in the range of `Aᵀ`. -/
private lemma mem_range_transpose_of_barrierOrthogonalKernel
    (A : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (hg : ∀ d : EuclideanSpace ℝ (Fin n), A.mulVec d = 0 → g ⬝ᵥ d = 0) :
    ∃ lam : EuclideanSpace ℝ (Fin m), A.transpose.mulVec lam = g := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)) := Matrix.toEuclideanLin A
  have hgOrth : g ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro d hd
    have hd0 : A.mulVec d = 0 := by
      simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hd
    -- Convert the kernel orthogonality goal back to the dot product used by the barrier route.
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hg d hd0
  rw [LinearMap.orthogonal_ker] at hgOrth
  have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin A.transpose := by
    dsimp [T]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rcases hgOrth with ⟨lam, hlam⟩
  refine ⟨lam, ?_⟩
  -- The Euclidean linear map associated to `Aᵀ` is exactly `A.transpose.mulVec`.
  rw [hadj] at hlam
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hlam

/-- Once a positive primal feasible point `x`
produces a transpose-range certificate for `c - τ / x`, one can reconstruct a `τ`-central-path
point by defining the slack coordinates as `s i = τ / x i`. -/
private lemma exists_centralPathPoint_of_primalFeasiblePoint_and_transposeRange
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {τ : ℝ}
    (hτ : 0 < τ) {x : EuclideanSpace ℝ (Fin n)}
    (hxA : A.mulVec x = b) (hxPos : EuclideanSpace.IsStrictlyPositive x)
    (hRange : ∃ lam : EuclideanSpace ℝ (Fin m), A.transpose.mulVec lam = fun i ↦ c i - τ / x i) :
    ∃ point : PrimalDual.State n m, IsCentralPathPoint A b c τ point := by
  rcases hRange with ⟨lam, hlam⟩
  let s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 <| fun i ↦ τ / x i
  let point : PrimalDual.State n m := ⟨x, lam, s⟩
  have hsPos : EuclideanSpace.IsStrictlyPositive s := by
    intro i
    simpa [s] using div_pos hτ (hxPos i)
  refine ⟨point, ?_⟩
  constructor
  · rw [mem_strictlyFeasibleSet_iff]
    refine ⟨hxA, ?_, hxPos, hsPos⟩
    -- The transpose-range witness is exactly the dual-feasibility equation for `point`.
    ext i
    have hi := congr_fun hlam i
    simp [point, s] at hi ⊢
    linarith
  · intro i
    have hxi : x i ≠ 0 := (hxPos i).ne'
    -- The chosen slack `s i = τ / x i` enforces the constant complementarity product.
    calc
      point.x i * point.s i = x i * (τ / x i) := by
        simp [point, s]
      _ = τ := by
        field_simp [hxi]

/-- If the strictly feasible set is nonempty, then
for each `τ > 0` there exists a `τ`-central-path point. -/
lemma exists_centralPathPoint
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    (strictlyFeasibleSet A b c).Nonempty →
      ∀ {τ : ℝ}, 0 < τ → ∃ point : PrimalDual.State n m, IsCentralPathPoint A b c τ point := by
  intro hFeasible τ hτ
  rcases hFeasible with ⟨z0, hz0⟩
  rcases exists_primalBarrierMinimizer A b c hz0 hτ with
    ⟨xτ, hxτA, hxτPos, hxτMin⟩
  have hOrth :
      ∀ d : EuclideanSpace ℝ (Fin n), A.mulVec d = 0 → ((fun i ↦ c i - τ / xτ i) ⬝ᵥ d = 0) :=
    barrierReducedCost_orthogonalKernel_of_isMinOn A b c hxτA hxτPos hxτMin
  let reducedCost : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 <| fun i ↦ c i - τ / xτ i
  rcases mem_range_transpose_of_barrierOrthogonalKernel
      A reducedCost (by
        intro d hd
        simpa [reducedCost] using hOrth d hd) with ⟨lam, hlam⟩
  -- The reduced-cost range certificate reconstructs the full `τ`-central-path point.
  exact exists_centralPathPoint_of_primalFeasiblePoint_and_transposeRange
    A b c hτ hxτA hxτPos ⟨lam, by simpa [reducedCost] using hlam⟩

/-- If `λ ↦ Aᵀ λ` is injective, a unique `τ`-central-path point exists for every `τ > 0` if and
only if the strictly feasible set `𝓕ᵒ` is nonempty. -/
theorem existsUnique_centralPathPoint_iff_strictFeasible
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (hAT : Function.Injective A.transpose.mulVec) :
    (∀ τ : ℝ, 0 < τ → ∃! point : PrimalDual.State n m, IsCentralPathPoint A b c τ point) ↔
      (strictlyFeasibleSet A b c).Nonempty := by
  constructor
  · intro hCentral
    -- The forward implication is the easy `τ = 1` specialization.
    exact strictlyFeasibleSet_nonempty_of_forall_existsUniqueCentral A b c hCentral
  · intro hFeasible τ hτ
    -- Combine the isolated existence step with the algebraic uniqueness lemma.
    rcases exists_centralPathPoint A b c hFeasible hτ with
      ⟨point, hPoint⟩
    refine ⟨point, hPoint, ?_⟩
    intro q hq
    exact (centralPathPoint_eq A b c τ point q hAT hPoint hq).symm

end LinearProgramming
