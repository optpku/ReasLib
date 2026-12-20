/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The upper half-space and its frontier

The open upper half-space in `ℝ^(n+1)` consists of points with positive last
coordinate. Its frontier consists of points with last coordinate zero.
Forgetting that coordinate identifies the frontier with `ℝ^n`, and appending
a zero coordinate gives the inverse.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

variable (n : ℕ)

/-- The open upper half-space `ℝ^n × (0, ∞)` inside `ℝ^(n+1)`, with the last coordinate as the
vertical variable. -/
def upperHalfSpace : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 < x (Fin.last n)}

/-- Membership in `upperHalfSpace n` is positivity of the last coordinate. -/
@[simp] theorem mem_upperHalfSpace_iff (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ upperHalfSpace n ↔ 0 < x (Fin.last n) :=
  Iff.rfl

/-- The boundary projection `ℝ^(n+1) → ℝ^n` forgetting the vertical coordinate. -/
def upperHalfSpaceBoundaryProjection (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ x (Fin.castSucc i)

/-- Evaluating the boundary projection forgets the last coordinate. -/
@[simp] theorem upperHalfSpaceBoundaryProjection_apply
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    upperHalfSpaceBoundaryProjection n x i = x (Fin.castSucc i) := by
  simp [upperHalfSpaceBoundaryProjection]

/-- The frontier of the upper half-space consists exactly of points whose last coordinate
vanishes. -/
theorem mem_frontier_upperHalfSpace_iff (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ frontier (upperHalfSpace n) ↔ x (Fin.last n) = 0 := by
  let coord : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ z (Fin.last n)
  have hopen : IsOpenMap coord := PiLp.isOpenMap_apply 2 _ (Fin.last n)
  have hcont : Continuous coord := PiLp.continuous_apply 2 _ (Fin.last n)
  change x ∈ frontier (coord ⁻¹' Set.Ioi (0 : ℝ)) ↔ coord x = 0
  rw [← hopen.preimage_frontier_eq_frontier_preimage hcont, frontier_Ioi]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]

/-- The canonical identification `∂(ℝ^n × (0, ∞)) ≃ ℝ^n` forgetting the vertical coordinate. -/
noncomputable def upperHalfSpaceFrontierEquiv :
    frontier (upperHalfSpace n) ≃ EuclideanSpace ℝ (Fin n) where
  toFun x := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ x.1 (Fin.castSucc i)
  invFun y :=
    ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm <|
        Fin.snoc ((EuclideanSpace.equiv (Fin n) ℝ) y) 0, by
      rw [mem_frontier_upperHalfSpace_iff]
      simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Fin.snoc_last]⟩
  left_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp only [PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv,
      WithLp.ofLp_toLp]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Fin.snoc_castSucc _ _ _
    · rw [Fin.snoc_last]
      exact ((mem_frontier_upperHalfSpace_iff n x.1).mp x.2).symm
  right_inv y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv,
      WithLp.ofLp_toLp, Fin.snoc_castSucc]

end ProbabilityTheory
