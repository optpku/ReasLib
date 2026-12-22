/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Run
public import ReasLib.Optimization.DFP.GeneratedPrefix
public import ReasLib.Optimization.LineSearch.Step

/-!
# DFP trajectories with a stopping tolerance

A stopped DFP run starts with a positive-definite inverse approximation and
follows the inverse DFP update whenever the gradient norm exceeds the
stopping tolerance. At each such stage the model records a positive step
size, the inverse secant equation, and the nonvanishing update denominators.

A generated prefix requires positive secant curvature at every preceding
stage as well as continued iteration. The inverse approximation is positive
definite at the end of any generated prefix.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section

namespace DFP
variable {n : ℕ}

/-- An inverse DFP trajectory with a stopping tolerance and a positive-definite initial
inverse approximation. The quasi-Newton laws govern the trajectory, and at every nonterminal
stage both update denominators are nonzero and the coordinate matrices obey the DFP recurrence. -/
structure StoppedRun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  ε : ℝ
  x : ℕ → EuclideanSpace ℝ (Fin n)
  H : ℕ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)
  g : ℕ → EuclideanSpace ℝ (Fin n)
  d : ℕ → EuclideanSpace ℝ (Fin n)
  α : ℕ → ℝ
  run : QuasiNewton.Run f ε x H g d α
  matrix0_posDef : (Matrix.toEuclideanLin.symm (H 0)).PosDef
  secant_denom_ne_zero (k : ℕ) (hk : ε < ‖g k‖) : dotProduct (x (k+1) - x k) (g (k+1) - g k) ≠ 0
  metric_denom_ne_zero (k : ℕ) (hk : ε < ‖g k‖) :
    dotProduct (g (k+1) - g k) ((Matrix.toEuclideanLin.symm (H k)).mulVec (g (k+1) - g k)) ≠ 0
  update_eq (k : ℕ) (hk : ε < ‖g k‖) :
    Matrix.toEuclideanLin.symm (H (k+1)) =
      dfpInverseUpdate (Matrix.toEuclideanLin.symm (H k)) (x (k+1)-x k) (g (k+1)-g k)

namespace StoppedRun
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Coordinate matrix of the inverse approximation. -/
abbrev matrix (A : StoppedRun f) (k : ℕ) := Matrix.toEuclideanLin.symm (A.H k)

/-- The initial coordinate matrix is symmetric by positive definiteness. -/
theorem matrix0_isSymm (A : StoppedRun f) : (A.matrix 0).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp A.matrix0_posDef.isHermitian

/-- At a nonterminal stage, the coordinate matrix advances by the inverse DFP formula
with the realized displacement and gradient difference. -/
theorem matrix_update_eq (A : StoppedRun f) {k : ℕ} (hk : A.ε < ‖A.g k‖) :
    A.matrix (k + 1) =
      dfpInverseUpdate (A.matrix k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) :=
  A.update_eq k hk

/-- The stopping criterion at a recorded stage. -/
def terminatedAt (A : StoppedRun f) (k : ℕ) := ‖A.g k‖ ≤ A.ε

/-- A run is generated through stage `k` when every stage strictly before `k` is nonterminal
and has positive secant curvature. -/
structure GeneratedThrough (A : StoppedRun f) (k : ℕ) : Prop where
  active : ∀ i < k, A.ε < ‖A.g i‖
  curvature : ∀ i < k, satisfiesCurvatureCondition (A.x (i+1)-A.x i) (A.g (i+1)-A.g i)

/-- Every DFP trajectory is generated through its initial stage. -/
def GeneratedThrough.zero (A : StoppedRun f) : GeneratedThrough A 0 :=
  ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- Generation through stage `k` is equivalent to nonterminality and positive secant
curvature at every earlier stage. -/
theorem GeneratedThrough.iff {A : StoppedRun f} {k : ℕ} :
    A.GeneratedThrough k ↔
      (∀ i < k, A.ε < ‖A.g i‖) ∧
      (∀ i < k, satisfiesCurvatureCondition (A.x (i + 1) - A.x i) (A.g (i + 1) - A.g i)) :=
  ⟨fun h => ⟨h.active, h.curvature⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Every stage strictly before the end of a generated prefix is nonterminal. -/
theorem GeneratedThrough.notStopped {A : StoppedRun f} {k i : ℕ} (h : A.GeneratedThrough k)
    (hi : i < k) : A.ε < ‖A.g i‖ := h.active i hi

/-- A DFP run generated through stage `k` is generated through every stage `m ≤ k`. -/
theorem GeneratedThrough.of_le {A : StoppedRun f} {k m : ℕ} (h : A.GeneratedThrough k)
    (hm : m ≤ k) : A.GeneratedThrough m :=
  ⟨fun i hi => h.active i (hi.trans_le hm), fun i hi => h.curvature i (hi.trans_le hm)⟩

/-- The displacement and gradient difference at each stage before the end of a generated
prefix satisfy the secant-curvature condition. -/
theorem GeneratedThrough.curvatureAt {A : StoppedRun f} {k i : ℕ}
    (h : A.GeneratedThrough k) (hi : i < k) :
    satisfiesCurvatureCondition (A.x (i + 1) - A.x i) (A.g (i + 1) - A.g i) :=
  h.curvature i hi

/-- If a run is generated through stage `k + 1`, stage `k` is nonterminal and has
positive secant curvature. -/
theorem GeneratedThrough.stepSpec {A : StoppedRun f} {k : ℕ}
    (h : A.GeneratedThrough (k + 1)) :
    A.ε < ‖A.g k‖ ∧
      satisfiesCurvatureCondition (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) :=
  ⟨h.notStopped (Nat.lt_succ_self k), h.curvatureAt (Nat.lt_succ_self k)⟩

/-- The inverse approximation at the end of a generated DFP prefix is positive definite. -/
theorem posDef_matrix_of_generated (A : StoppedRun f) (k : ℕ)
    (h : A.GeneratedThrough k) : (A.matrix k).PosDef :=
  DFP.posDef_of_curvature_prefix A.matrix (fun i => A.x (i + 1) - A.x i)
    (fun i => A.g (i + 1) - A.g i) k A.matrix0_posDef
    (fun _ hi => satisfiesCurvatureCondition_iff_dotProduct_pos.mp (h.curvatureAt hi))
    (fun _ hi => A.matrix_update_eq (h.notStopped hi))

/-- At each recorded iterate, the gradient of the objective equals the stored gradient. -/
theorem gradient_eq (A : StoppedRun f) (k : ℕ) : gradient f (A.x k) = A.g k :=
  (A.run.hasGradientAt k).gradient

/-- At a nonterminal stage the search direction is the negative action of the inverse
approximation's coordinate matrix on the gradient. -/
theorem direction_eq_matrix (A : StoppedRun f) {k : ℕ} (hk : A.ε < ‖A.g k‖) :
    A.d k = -(A.matrix k).toEuclideanLin (A.g k) := by simpa using A.run.direction_eq k hk

/-- At a nonterminal stage the direction is the negative inverse approximation applied to
the gradient, and the positive step size times that direction gives the displacement.
The next approximation satisfies the inverse secant equation and the DFP matrix update,
whose two denominators are nonzero. -/
theorem stepSpec
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : StoppedRun f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    A.d k = -(A.H k (A.g k)) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      satisfiesQuasiNewtonEquation (A.H (k + 1)) (A.g (k + 1) - A.g k) (A.x (k + 1) - A.x k) ∧
      dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ≠ 0 ∧
      dotProduct (A.g (k + 1) - A.g k)
        ((A.matrix k).mulVec (A.g (k + 1) - A.g k)) ≠ 0 ∧
      A.matrix (k + 1) =
        dfpInverseUpdate (A.matrix k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) :=
  let ⟨hd, hα, hx, hQN⟩ := A.run.stepSpec hNotStopped
  ⟨hd, hα, hx, hQN, A.secant_denom_ne_zero k hNotStopped,
    A.metric_denom_ne_zero k hNotStopped, A.update_eq k hNotStopped⟩

end StoppedRun
end DFP
