/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Generalized elimination for equality constraints

A nonsingular coordinate change splits the variables into basic and
nonbasic blocks. A supplied elimination map expresses the basic
coordinates in terms of the nonbasic ones, so minimization on the
transformed feasible set reduces to minimization along its graph.

Differentiating the graph constraint gives a relation between its
Jacobian blocks. When the basic block is nonsingular and a multiplier
satisfies basic stationarity, the reduced gradient is the nonbasic
component of the Lagrangian stationarity residual.
-/

@[expose] public section

noncomputable section

open scoped Gradient Topology

namespace EqualityConstrained

variable {n m : ℕ}

/-- A nonsingular real matrix `S` with a split after its first `m` columns, giving the
coordinate reconstruction `x = S_B w_B + S_N w_N`. -/
structure GeneralizedEliminationGeometry (n m : ℕ) where
  m_le_n : m ≤ n
  S : Matrix (Fin n) (Fin n) ℝ
  hS : IsUnit S

namespace GeneralizedEliminationGeometry

/-- The basic block `S_B` is the first `m` columns of the nonsingular matrix `S`. -/
def basicBlock (G : GeneralizedEliminationGeometry n m) :
    Matrix (Fin n) (Fin m) ℝ :=
  G.S.submatrix id (fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 G.m_le_n⟩)

/-- Unfolding formula for `basicBlock`. -/
theorem basicBlock_eq (G : GeneralizedEliminationGeometry n m) :
    G.basicBlock = G.S.submatrix id (fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 G.m_le_n⟩) :=
  rfl

/-- The nonbasic block `S_N` is the remaining `n - m` columns of the nonsingular matrix `S`. -/
def nonbasicBlock (G : GeneralizedEliminationGeometry n m) :
    Matrix (Fin n) (Fin (n - m)) ℝ :=
  G.S.submatrix id
    (fun i : Fin (n - m) ↦
      ⟨m + i.1, by
        simpa [Nat.add_sub_of_le G.m_le_n] using Nat.add_lt_add_left i.2 m⟩)

/-- Unfolding formula for `nonbasicBlock`. -/
theorem nonbasicBlock_eq (G : GeneralizedEliminationGeometry n m) :
    G.nonbasicBlock =
      G.S.submatrix id
        (fun i : Fin (n - m) ↦
          ⟨m + i.1, by
            simpa [Nat.add_sub_of_le G.m_le_n] using Nat.add_lt_add_left i.2 m⟩) :=
  rfl

/-- The transformed point `x = S_B w_B + S_N w_N` determined by the elimination geometry. -/
def point (G : GeneralizedEliminationGeometry n m)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin G.basicBlock wB + Matrix.toEuclideanLin G.nonbasicBlock wN

/-- Unfolding formula for `point`. -/
theorem point_eq (G : GeneralizedEliminationGeometry n m)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    G.point wB wN =
      Matrix.toEuclideanLin G.basicBlock wB + Matrix.toEuclideanLin G.nonbasicBlock wN :=
  rfl

end GeneralizedEliminationGeometry

/-- The Jacobian matrix of the constraint map `c : x ↦ c(x)` at `x`, written in the Euclidean
bases, with the ambient coordinates as columns and the constraint coordinates as rows. -/
abbrev constraintJacobian
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ c x).toLinearMap

/-- Unfolding formula for `constraintJacobian`. -/
theorem constraintJacobian_eq
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    constraintJacobian c x =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ c x).toLinearMap :=
  rfl

/-- The Euclidean action of the constraint Jacobian at `x` is the derivative of `c` at `x`. -/
lemma constraintJacobian_apply
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (constraintJacobian c x) u =
      fderiv ℝ c x u := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, constraintJacobian_eq, Matrix.toLin_toMatrix]
  rfl

/-- A generalized elimination method splits the coordinates of a nonsingular matrix `S` into
basic and nonbasic blocks. Its map `phiBar` gives exactly the basic coordinate that solves
`c (S_B w_B + S_N w_N) = 0` for each nonbasic coordinate. -/
structure GeneralizedEliminationMethod (n m : ℕ) extends GeneralizedEliminationGeometry n m where
  constraint : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  phiBar : EuclideanSpace ℝ (Fin (n - m)) → EuclideanSpace ℝ (Fin m)
  eliminationEq (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    constraint (toGeneralizedEliminationGeometry.point wB wN) =
      0 ↔
    wB = phiBar wN

namespace GeneralizedEliminationMethod

/-- The basic block `S_B` is the first `m` columns of the nonsingular matrix `S`. -/
def basicBlock (M : GeneralizedEliminationMethod n m) :
    Matrix (Fin n) (Fin m) ℝ :=
  M.toGeneralizedEliminationGeometry.basicBlock

/-- Unfolding formula for `basicBlock`. -/
theorem basicBlock_eq (M : GeneralizedEliminationMethod n m) :
    M.basicBlock = M.S.submatrix id (fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 M.m_le_n⟩) :=
  M.toGeneralizedEliminationGeometry.basicBlock_eq

/-- The nonbasic block `S_N` is the remaining `n - m` columns of the nonsingular matrix `S`. -/
def nonbasicBlock (M : GeneralizedEliminationMethod n m) :
    Matrix (Fin n) (Fin (n - m)) ℝ :=
  M.toGeneralizedEliminationGeometry.nonbasicBlock

/-- Unfolding formula for `nonbasicBlock`. -/
theorem nonbasicBlock_eq (M : GeneralizedEliminationMethod n m) :
    M.nonbasicBlock =
      M.S.submatrix id
        (fun i : Fin (n - m) ↦
          ⟨m + i.1, by
            simpa [Nat.add_sub_of_le M.m_le_n] using Nat.add_lt_add_left i.2 m⟩) :=
  M.toGeneralizedEliminationGeometry.nonbasicBlock_eq

/-- The transformed point `x = S_B w_B + S_N w_N` used in generalized elimination. -/
def point (M : GeneralizedEliminationMethod n m)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    EuclideanSpace ℝ (Fin n) :=
  M.toGeneralizedEliminationGeometry.point wB wN

/-- Unfolding formula for `point`. -/
theorem point_eq (M : GeneralizedEliminationMethod n m)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.point wB wN =
      Matrix.toEuclideanLin M.basicBlock wB + Matrix.toEuclideanLin M.nonbasicBlock wN :=
  M.toGeneralizedEliminationGeometry.point_eq wB wN

/-- The point on the elimination graph over `w_N`, namely `S_B (phiBar w_N) + S_N w_N`. -/
def graphPoint (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    EuclideanSpace ℝ (Fin n) :=
  M.point (M.phiBar wN) wN

/-- Unfolding formula for `graphPoint`. -/
theorem graphPoint_eq (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.graphPoint wN = M.point (M.phiBar wN) wN :=
  rfl

/-- The reduced feasible set on nonbasic variables induced by `X` and a generalized-elimination
owner `M`. -/
abbrev reducedFeasibleSet
    (M : GeneralizedEliminationMethod n m) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n - m))) :=
  M.graphPoint ⁻¹' X

/-- Membership in `M.reducedFeasibleSet X` means that the elimination-graph point stays in `X`.
-/
@[simp] theorem mem_reducedFeasibleSet_iff
    (M : GeneralizedEliminationMethod n m) (X : Set (EuclideanSpace ℝ (Fin n)))
    (wN : EuclideanSpace ℝ (Fin (n - m))) :
    wN ∈ M.reducedFeasibleSet X ↔ M.graphPoint wN ∈ X :=
  Iff.rfl

/-- The reduced objective `bar f(w_N) = f (S_B (phiBar w_N) + S_N w_N)`. -/
def reducedObjective (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m))) : ℝ :=
  f (M.graphPoint wN)

/-- Unfolding formula for `reducedObjective`. -/
theorem reducedObjective_eq (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.reducedObjective f wN = f (M.graphPoint wN) :=
  rfl

/-- The transformed constraint equation is solved exactly by the eliminated basic variable
`w_B = phiBar w_N`. -/
theorem constraint_eq_zero_iff_eq_phiBar
    (M : GeneralizedEliminationMethod n m)
    (wB : EuclideanSpace ℝ (Fin m)) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.constraint (M.point wB wN) = 0 ↔ wB = M.phiBar wN :=
  M.eliminationEq wB wN

/-- The elimination map `phiBar` satisfies the transformed constraint equation `c (S_B w_B +
S_N w_N) = 0` at the eliminated basic point `w_B = phiBar w_N`. -/
theorem constraint_eq_zero (M : GeneralizedEliminationMethod n m)
    (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.constraint (M.graphPoint wN) = 0 := by
  exact (M.constraint_eq_zero_iff_eq_phiBar (M.phiBar wN) wN).2 rfl

/-- The transformed feasible set consists of the points `x = S_B w_B + S_N w_N` satisfying the
constraint equation `c x = 0`. -/
def transformedFeasibleSet (M : GeneralizedEliminationMethod n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | ∃ wB : EuclideanSpace ℝ (Fin m), ∃ wN : EuclideanSpace ℝ (Fin (n - m)), x = M.point wB wN ∧ M.constraint x = 0 }

/-- Membership in the transformed feasible set is equivalent to the eliminated parametrization
`x = S_B (phiBar w_N) + S_N w_N`. -/
theorem mem_transformedFeasibleSet_iff
    (M : GeneralizedEliminationMethod n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ M.transformedFeasibleSet ↔
      x ∈ Set.range M.graphPoint := by
  constructor
  · rintro ⟨wB, wN, rfl, hw⟩
    refine ⟨wN, ?_⟩
    rw [M.graphPoint_eq, (M.constraint_eq_zero_iff_eq_phiBar wB wN).1 hw]
  · rintro ⟨wN, rfl⟩
    exact ⟨M.phiBar wN, wN, rfl, M.constraint_eq_zero wN⟩

/-- The transformed feasible set is exactly the range of the eliminated parametrization. -/
theorem transformedFeasibleSet_eq_range
    (M : GeneralizedEliminationMethod n m) :
    M.transformedFeasibleSet = Set.range M.graphPoint := by
  ext x
  exact M.mem_transformedFeasibleSet_iff x

/-- Minimizing `f` on the transformed feasible set
`{x | ∃ w_B, ∃ w_N, x = S_B w_B + S_N w_N ∧ c x = 0}` is equivalent to minimizing the
reduced objective `bar f` over all nonbasic coordinates. -/
theorem isMinOn_point_iff_isMinOn_reducedObjective
    (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    IsMinOn
        f
        M.transformedFeasibleSet
        (M.graphPoint wN) ↔
      IsMinOn (M.reducedObjective f) Set.univ wN := by
  rw [isMinOn_iff, isMinOn_univ_iff]
  constructor
  · intro h yN
    exact h (M.graphPoint yN) ((M.mem_transformedFeasibleSet_iff _).2 ⟨yN, rfl⟩)
  · intro h x hx
    rcases (M.mem_transformedFeasibleSet_iff x).1 hx with ⟨yN, rfl⟩
    exact h yN

/-- The reduced gradient `bar g(w_N) = ∇_{w_N} bar f(w_N)` of the generalized elimination
objective. -/
def reducedGradient (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    EuclideanSpace ℝ (Fin (n - m)) :=
  gradient (M.reducedObjective f) wN

/-- Unfolding formula for `reducedGradient`. -/
theorem reducedGradient_eq (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.reducedGradient f wN = gradient (M.reducedObjective f) wN :=
  rfl

/-- The Jacobian matrix of the eliminated basic-variable map `phiBar : w_N ↦ w_B`,
written with the nonbasic-variable basis on the domain and the basic-variable basis on the
codomain. -/
abbrev eliminatedBasicJacobian
    (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    Matrix (Fin m) (Fin (n - m)) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin (n - m)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ M.phiBar wN).toLinearMap

/-- Unfolding formula for `eliminatedBasicJacobian`. -/
theorem eliminatedBasicJacobian_eq
    (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m))) :
    M.eliminatedBasicJacobian wN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin (n - m)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ M.phiBar wN).toLinearMap :=
  rfl

/-- Pairing against `Aᵀ g` is the same as pairing
`g` against `A v`. -/
private lemma inner_toEuclideanLin_transpose_apply
    {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ)
    (g : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (Matrix.toEuclideanLin A.transpose g) v =
      inner ℝ g (Matrix.toEuclideanLin A v) := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A.transpose) = Matrix.toEuclideanLin A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A.transpose)).symm
  -- Move the transpose action across the inner product via the adjoint.
  calc
    inner ℝ (Matrix.toEuclideanLin A.transpose g) v =
        inner ℝ g (LinearMap.adjoint (Matrix.toEuclideanLin A.transpose) v) := by
            symm
            simpa using
              (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A.transpose) g v)
    _ = inner ℝ g (Matrix.toEuclideanLin A v) := by
          rw [hadj]

/-- The eliminated basic Jacobian matrix acts by
the derivative of `phiBar`. -/
lemma eliminatedBasicJacobian_apply
    (M : GeneralizedEliminationMethod n m) (wN v : EuclideanSpace ℝ (Fin (n - m))) :
    Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN) v =
      fderiv ℝ M.phiBar wN v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, M.eliminatedBasicJacobian_eq,
    Matrix.toLin_toMatrix]
  rfl

/-- At a point where `phiBar` is differentiable, the graph derivative is the basic-block
action on `D phiBar(w_N)` plus the nonbasic block. -/
lemma graphPoint_hasFDerivAt
    (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN) :
    HasFDerivAt M.graphPoint
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.basicBlock)).comp
          (fderiv ℝ M.phiBar wN) +
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.nonbasicBlock))
      wN := by
  have hBasic :
      HasFDerivAt
        (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ Matrix.toEuclideanLin M.basicBlock (M.phiBar yN))
        ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.basicBlock)).comp
          (fderiv ℝ M.phiBar wN))
        wN := by
    -- Differentiate the basic-block contribution by composing the linear block map with `phiBar`.
    exact (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.basicBlock)).hasFDerivAt.comp
      wN hPhiBar.hasFDerivAt
  have hNonbasic :
      HasFDerivAt
        (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ Matrix.toEuclideanLin M.nonbasicBlock yN)
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.nonbasicBlock))
        wN := by
    -- The nonbasic-block contribution is linear, so its derivative is itself.
    exact (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.nonbasicBlock)).hasFDerivAt
  have hGraphEq :
      (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦
        Matrix.toEuclideanLin M.basicBlock (M.phiBar yN) +
          Matrix.toEuclideanLin M.nonbasicBlock yN) = M.graphPoint := by
    funext yN
    simp [M.graphPoint_eq, M.point_eq]
  -- Differentiate the explicit graph formula `S_B (phiBar yN) + S_N yN`.
  rw [← hGraphEq]
  exact hBasic.add hNonbasic

/-- Differentiating the constant graph constraint
first gives the untransposed Jacobian identity
`(∇ c(x)) * S_B * D phiBar(w_N) + (∇ c(x)) * S_N = 0`. -/
lemma eliminatedConstraintDerivativeRelation_untransposed
    (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN)
    (hc : DifferentiableAt ℝ M.constraint (M.graphPoint wN)) :
    ((constraintJacobian M.constraint (M.graphPoint wN)) * M.basicBlock) *
        M.eliminatedBasicJacobian wN +
      (constraintJacobian M.constraint (M.graphPoint wN)) *
        M.nonbasicBlock =
        0 := by
  let graphDeriv : EuclideanSpace ℝ (Fin (n - m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.basicBlock)).comp
        (fderiv ℝ M.phiBar wN) +
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.nonbasicBlock))
  have hGraph :
      HasFDerivAt M.graphPoint graphDeriv wN := by
    -- Reuse the explicit derivative of the elimination graph.
    simpa [graphDeriv] using M.graphPoint_hasFDerivAt wN hPhiBar
  have hGraphDiff : DifferentiableAt ℝ M.graphPoint wN := hGraph.differentiableAt
  have hGraphConstraintFDeriv :
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ M.constraint (M.graphPoint yN)) wN =
        (fderiv ℝ M.constraint (M.graphPoint wN)).comp graphDeriv := by
    -- Apply the chain rule to `constraint ∘ graphPoint`.
    calc
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ M.constraint (M.graphPoint yN)) wN
          = fderiv ℝ (M.constraint ∘ M.graphPoint) wN := by
              rfl
      _ = (fderiv ℝ M.constraint (M.graphPoint wN)).comp (fderiv ℝ M.graphPoint wN) := by
            simpa using
              (fderiv_comp (x := wN) (f := M.graphPoint) (g := M.constraint) hc hGraphDiff)
      _ = (fderiv ℝ M.constraint (M.graphPoint wN)).comp graphDeriv := by
            rw [hGraph.fderiv]
  have hConstraint :
      ∀ᶠ yN in 𝓝 wN, M.constraint (M.graphPoint yN) = 0 :=
    Filter.Eventually.of_forall M.constraint_eq_zero
  have hConst :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ M.constraint (M.graphPoint yN))
        (0 : EuclideanSpace ℝ (Fin (n - m)) →L[ℝ] EuclideanSpace ℝ (Fin m)) wN :=
    -- The graph constraint is identically zero, so its derivative vanishes.
    hasFDerivAt_zero_of_eventually_const (0 : EuclideanSpace ℝ (Fin m)) hConstraint
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hBasicMap :
      Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN) v =
        fderiv ℝ M.phiBar wN v := by
    simpa using M.eliminatedBasicJacobian_apply wN v
  have hBasicContribution :
      Matrix.toEuclideanLin
          (((constraintJacobian M.constraint (M.graphPoint wN)) *
              M.basicBlock) *
            M.eliminatedBasicJacobian wN)
          v =
        fderiv ℝ M.constraint (M.graphPoint wN)
          (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v)) := by
    -- Normalize the two matrix products into the derivative of `constraint` along the basic part.
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      hBasicMap, constraintJacobian_apply]
  have hNonbasicContribution :
      Matrix.toEuclideanLin
          ((constraintJacobian M.constraint (M.graphPoint wN)) *
            M.nonbasicBlock)
          v =
        fderiv ℝ M.constraint (M.graphPoint wN)
          (Matrix.toEuclideanLin M.nonbasicBlock v) := by
    -- Normalize the nonbasic block term in the same way.
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      constraintJacobian_apply]
  have hZeroApply :
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ M.constraint (M.graphPoint yN)) wN v = 0 := by
    rw [hConst.fderiv]
    simp
  have hChainApply :
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin (n - m)) ↦ M.constraint (M.graphPoint yN)) wN v =
        fderiv ℝ M.constraint (M.graphPoint wN)
            (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v)) +
          fderiv ℝ M.constraint (M.graphPoint wN)
            (Matrix.toEuclideanLin M.nonbasicBlock v) := by
    -- Evaluate the chain rule using the explicit derivative of the elimination graph.
    rw [hGraphConstraintFDeriv]
    simp [graphDeriv, ContinuousLinearMap.comp_apply]
  have hVec :
      Matrix.toEuclideanLin
          (((constraintJacobian M.constraint (M.graphPoint wN)) *
              M.basicBlock) *
            M.eliminatedBasicJacobian wN +
            (constraintJacobian M.constraint (M.graphPoint wN)) *
              M.nonbasicBlock)
          v =
        0 := by
    calc
      Matrix.toEuclideanLin
          (((constraintJacobian M.constraint (M.graphPoint wN)) *
              M.basicBlock) *
            M.eliminatedBasicJacobian wN +
            (constraintJacobian M.constraint (M.graphPoint wN)) *
              M.nonbasicBlock)
          v
          =
        Matrix.toEuclideanLin
            (((constraintJacobian M.constraint (M.graphPoint wN)) *
                M.basicBlock) *
              M.eliminatedBasicJacobian wN)
            v +
          Matrix.toEuclideanLin
            ((constraintJacobian M.constraint (M.graphPoint wN)) *
              M.nonbasicBlock)
            v := by
              simp
      _ =
        fderiv ℝ M.constraint (M.graphPoint wN)
            (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v)) +
          fderiv ℝ M.constraint (M.graphPoint wN)
            (Matrix.toEuclideanLin M.nonbasicBlock v) := by
              rw [hBasicContribution, hNonbasicContribution]
      _ = 0 := by
            simpa [hChainApply] using hZeroApply
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hVec

/-- If `phiBar` is differentiable at `wN` and `f` is differentiable at the graph point, the
reduced gradient is `S_Nᵀ ∇f` plus the correction `D phiBar(wN)ᵀ S_Bᵀ ∇f`. -/
lemma reducedGradient_eq_nonbasicGradient_add_basicContribution
    (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN)
    (hf : DifferentiableAt ℝ f (M.graphPoint wN)) :
    M.reducedGradient f wN =
      Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f (M.graphPoint wN)) +
        Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
          (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f (M.graphPoint wN))) := by
  let graphDeriv : EuclideanSpace ℝ (Fin (n - m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.basicBlock)).comp
        (fderiv ℝ M.phiBar wN) +
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M.nonbasicBlock))
  have hGraph :
      HasFDerivAt M.graphPoint graphDeriv wN := by
    -- Reuse the explicit derivative of the elimination graph inside the reduced objective.
    simpa [graphDeriv] using M.graphPoint_hasFDerivAt wN hPhiBar
  have hGraphDiff : DifferentiableAt ℝ M.graphPoint wN := hGraph.differentiableAt
  have hReducedObjectiveFDeriv :
      fderiv ℝ (M.reducedObjective f) wN =
        (fderiv ℝ f (M.graphPoint wN)).comp graphDeriv := by
    -- Differentiate `bar f = f ∘ graphPoint`.
    calc
      fderiv ℝ (M.reducedObjective f) wN
          = fderiv ℝ (f ∘ M.graphPoint) wN := by
              rfl
      _ = (fderiv ℝ f (M.graphPoint wN)).comp (fderiv ℝ M.graphPoint wN) := by
            simpa using (fderiv_comp (x := wN) (f := M.graphPoint) (g := f) hf hGraphDiff)
      _ = (fderiv ℝ f (M.graphPoint wN)).comp graphDeriv := by
            rw [hGraph.fderiv]
  have hReducedObjectiveDiff : DifferentiableAt ℝ (M.reducedObjective f) wN := by
    -- The reduced objective is differentiable because both factors of the composition are.
    have hCompDiff : DifferentiableAt ℝ (f ∘ M.graphPoint) wN := by
      exact hf.comp wN hGraphDiff
    have hEq : M.reducedObjective f = f ∘ M.graphPoint := by
      funext yN
      rfl
    exact hCompDiff.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hEq.symm)
  have hReducedGrad :
      HasGradientAt (M.reducedObjective f) (M.reducedGradient f wN) wN := by
    -- Unfold `reducedGradient` into the gradient of the reduced objective.
    simpa [M.reducedGradient_eq] using hReducedObjectiveDiff.hasGradientAt
  have hObjectiveGrad :
      HasGradientAt f (gradient f (M.graphPoint wN)) (M.graphPoint wN) := by
    -- Read the ambient derivative of `f` through its gradient at the graph point.
    simpa using hf.hasGradientAt
  -- Compare the reduced gradient and the claimed formula via the Euclidean dual pairing.
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - m)))).injective
  ext v
  calc
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - m))) (M.reducedGradient f wN)) v
        = fderiv ℝ (M.reducedObjective f) wN v := by
            rw [hReducedGrad.hasFDerivAt.fderiv]
    _ = fderiv ℝ f (M.graphPoint wN) (graphDeriv v) := by
          rw [hReducedObjectiveFDeriv]
          simp [ContinuousLinearMap.comp_apply]
    _ = inner ℝ (gradient f (M.graphPoint wN)) (graphDeriv v) := by
          rw [hObjectiveGrad.hasFDerivAt.fderiv]
          rfl
    _ = inner ℝ (gradient f (M.graphPoint wN))
          (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v) +
            Matrix.toEuclideanLin M.nonbasicBlock v) := by
          simp [graphDeriv, ContinuousLinearMap.comp_apply]
    _ = inner ℝ (gradient f (M.graphPoint wN))
          (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v)) +
        inner ℝ (gradient f (M.graphPoint wN))
          (Matrix.toEuclideanLin M.nonbasicBlock v) := by
          rw [inner_add_right]
    _ = inner ℝ
          (Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
            (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f (M.graphPoint wN))))
          v +
        inner ℝ
          (Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f (M.graphPoint wN)))
          v := by
          congr 1
          · calc
              inner ℝ (gradient f (M.graphPoint wN))
                  (Matrix.toEuclideanLin M.basicBlock (fderiv ℝ M.phiBar wN v))
                  =
                inner ℝ
                  (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f (M.graphPoint wN)))
                  (fderiv ℝ M.phiBar wN v) := by
                    symm
                    exact inner_toEuclideanLin_transpose_apply
                      M.basicBlock
                      (gradient f (M.graphPoint wN))
                      (fderiv ℝ M.phiBar wN v)
            _ = inner ℝ
                  (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f (M.graphPoint wN)))
                  (Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN) v) := by
                    rw [M.eliminatedBasicJacobian_apply wN v]
            _ = inner ℝ
                  (Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
                    (Matrix.toEuclideanLin M.basicBlock.transpose
                      (gradient f (M.graphPoint wN))))
                  v := by
                    symm
                    exact inner_toEuclideanLin_transpose_apply
                      (M.eliminatedBasicJacobian wN)
                      (Matrix.toEuclideanLin M.basicBlock.transpose
                        (gradient f (M.graphPoint wN)))
                      v
          · symm
            exact inner_toEuclideanLin_transpose_apply
              M.nonbasicBlock
              (gradient f (M.graphPoint wN))
              v
    _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - m)))
          (Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f (M.graphPoint wN)) +
            Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
              (Matrix.toEuclideanLin M.basicBlock.transpose
                (gradient f (M.graphPoint wN))))) v := by
          simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, add_comm]

/-- Differentiating the built-in feasibility identity
`c (S_B (phiBar w_N) + S_N w_N) = 0` yields the matrix relation used to solve for
`D phiBar(w_N)`. -/
theorem eliminatedConstraintDerivativeRelation
    (M : GeneralizedEliminationMethod n m) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN)
    (hc : DifferentiableAt ℝ M.constraint (M.graphPoint wN)) :
    (M.eliminatedBasicJacobian wN).transpose *
        (M.basicBlock.transpose *
          (constraintJacobian M.constraint
            (M.graphPoint wN)).transpose) +
      (M.nonbasicBlock.transpose *
        (constraintJacobian M.constraint
          (M.graphPoint wN)).transpose) =
        0 := by
  have hUntransposed :
      ((constraintJacobian M.constraint (M.graphPoint wN)) * M.basicBlock) *
          M.eliminatedBasicJacobian wN +
        (constraintJacobian M.constraint (M.graphPoint wN)) *
          M.nonbasicBlock =
          0 :=
    M.eliminatedConstraintDerivativeRelation_untransposed wN hPhiBar hc
  -- Transpose the graph-constraint identity to reverse the order of the matrix factors.
  simpa [Matrix.transpose_add, Matrix.transpose_mul] using congrArg Matrix.transpose hUntransposed

/-- The basic-block stationarity equation
`S_Bᵀ [∇ f(x) - ∇ c(x)ᵀ λ] = 0` at the transformed point
`x = S_B (phiBar w_N) + S_N w_N`. -/
def multiplierEquation (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  let x := M.graphPoint wN
  Matrix.toEuclideanLin M.basicBlock.transpose
      (gradient f x -
        Matrix.toEuclideanLin
          (constraintJacobian M.constraint x).transpose lam) =
        0

/-- Unfolding formula for `multiplierEquation`. -/
theorem multiplierEquation_iff (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    M.multiplierEquation f wN lam ↔
      Matrix.toEuclideanLin M.basicBlock.transpose
          (gradient f (M.graphPoint wN) -
            Matrix.toEuclideanLin
              (constraintJacobian M.constraint
                (M.graphPoint wN)).transpose lam) =
        0 := by
  rfl

/-- If `phiBar`, `f` and the constraint are differentiable at the relevant points and
`S_Bᵀ Jᵀ` is nonsingular at the graph point, every multiplier satisfying
`S_Bᵀ (∇f - Jᵀ λ) = 0` gives the reduced gradient `S_Nᵀ (∇f - Jᵀ λ)`.
The derivative relation follows by differentiating the built-in feasibility law. -/
theorem reducedGradient_eq_nonbasicStationarityResidual
    (M : GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN)
    (hf : DifferentiableAt ℝ f (M.graphPoint wN))
    (hc : DifferentiableAt ℝ M.constraint (M.graphPoint wN))
    (hNonsingular :
      IsUnit
        (M.basicBlock.transpose *
          (constraintJacobian M.constraint
            (M.graphPoint wN)).transpose))
    (hMultiplier : M.multiplierEquation f wN lam) :
    M.reducedGradient f wN =
      Matrix.toEuclideanLin M.nonbasicBlock.transpose
        (gradient f (M.graphPoint wN) -
          Matrix.toEuclideanLin
            (constraintJacobian M.constraint
              (M.graphPoint wN)).transpose lam) := by
  let x := M.graphPoint wN
  let J : Matrix (Fin m) (Fin n) ℝ := constraintJacobian M.constraint x
  have _hBasicConstraintUnit : IsUnit (M.basicBlock.transpose * J.transpose) := by
    simpa [x, J] using hNonsingular
  have hReduced :
      M.reducedGradient f wN =
        Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f x) +
          Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
            (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f x)) := by
    -- Start from the chain-rule expansion of the reduced gradient along the elimination graph.
    simpa [x] using
      M.reducedGradient_eq_nonbasicGradient_add_basicContribution f wN hPhiBar hf
  have hBasicResidual :
      Matrix.toEuclideanLin M.basicBlock.transpose (gradient f x) =
        Matrix.toEuclideanLin (M.basicBlock.transpose * J.transpose) lam := by
    have hEq :
        Matrix.toEuclideanLin M.basicBlock.transpose
            (gradient f x - Matrix.toEuclideanLin J.transpose lam) =
          0 := by
      simpa [x, J] using (M.multiplierEquation_iff f wN lam).1 hMultiplier
    -- Rewrite the multiplier equation into an equality for the basic-block contribution.
    have hSub :
        Matrix.toEuclideanLin M.basicBlock.transpose (gradient f x) -
          Matrix.toEuclideanLin M.basicBlock.transpose
            (Matrix.toEuclideanLin J.transpose lam) =
          0 := by
      simpa [map_sub] using hEq
    have hBasicEq :
        Matrix.toEuclideanLin M.basicBlock.transpose (gradient f x) =
          Matrix.toEuclideanLin M.basicBlock.transpose
            (Matrix.toEuclideanLin J.transpose lam) := by
      exact sub_eq_zero.mp hSub
    simpa [J, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hBasicEq
  have hConstraintApply :
      Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
          (Matrix.toEuclideanLin (M.basicBlock.transpose * J.transpose) lam) +
        Matrix.toEuclideanLin M.nonbasicBlock.transpose
          (Matrix.toEuclideanLin J.transpose lam) =
          0 := by
    have hMatrix :
        (M.eliminatedBasicJacobian wN).transpose * (M.basicBlock.transpose * J.transpose) +
          M.nonbasicBlock.transpose * J.transpose =
          0 := by
      simpa [x, J] using M.eliminatedConstraintDerivativeRelation wN hPhiBar hc
    -- Apply the derivative relation to the multiplier vector `lam`.
    have hApply :=
      congrArg
        (fun A : Matrix (Fin (n - m)) (Fin m) ℝ => Matrix.toEuclideanLin A lam)
        hMatrix
    simpa [J, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hApply
  -- Substitute the multiplier equation and then cancel the basic contribution with the
  -- differentiated graph-constraint relation.
  calc
    M.reducedGradient f wN
        = Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f x) +
            Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
              (Matrix.toEuclideanLin M.basicBlock.transpose (gradient f x)) := hReduced
    _ = Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f x) +
          Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
            (Matrix.toEuclideanLin (M.basicBlock.transpose * J.transpose) lam) := by
              rw [hBasicResidual]
    _ = Matrix.toEuclideanLin M.nonbasicBlock.transpose (gradient f x) -
          Matrix.toEuclideanLin M.nonbasicBlock.transpose
            (Matrix.toEuclideanLin J.transpose lam) := by
              have hCancel :
                  Matrix.toEuclideanLin (M.eliminatedBasicJacobian wN).transpose
                      (Matrix.toEuclideanLin (M.basicBlock.transpose * J.transpose) lam) =
                    -Matrix.toEuclideanLin M.nonbasicBlock.transpose
                      (Matrix.toEuclideanLin J.transpose lam) := by
                exact eq_neg_of_add_eq_zero_left hConstraintApply
              rw [hCancel]
              simp [sub_eq_add_neg]
    _ = Matrix.toEuclideanLin M.nonbasicBlock.transpose
          (gradient f x - Matrix.toEuclideanLin J.transpose lam) := by
            symm
            exact map_sub (Matrix.toEuclideanLin M.nonbasicBlock.transpose)
              (gradient f x) (Matrix.toEuclideanLin J.transpose lam)
    _ = Matrix.toEuclideanLin M.nonbasicBlock.transpose
          (gradient f (M.graphPoint wN) -
            Matrix.toEuclideanLin
              (constraintJacobian M.constraint
                (M.graphPoint wN)).transpose lam) := by
            simp [x, J]

end GeneralizedEliminationMethod

/-- At the graph point over `wN`, the point lies in `feasibleSet`, the elimination map is
differentiable at `wN`, and the objective and stage constraint are differentiable at the
graph point. The basic constraint block `S_Bᵀ J_cᵀ` is nonsingular, and `lam` satisfies
the multiplier equation. -/
structure GeneralizedEliminationStageValid
    (objective : EuclideanSpace ℝ (Fin n) → ℝ) (feasibleSet : Set (EuclideanSpace ℝ (Fin n)))
    (M : GeneralizedEliminationMethod n m)
    (wN : EuclideanSpace ℝ (Fin (n - m))) (lam : EuclideanSpace ℝ (Fin m)) : Prop where
  mem_feasibleSet : M.graphPoint wN ∈ feasibleSet
  phiBar_differentiable :
    DifferentiableAt ℝ M.phiBar wN
  objective_differentiable :
    DifferentiableAt ℝ objective (M.graphPoint wN)
  constraint_differentiable :
    DifferentiableAt ℝ M.constraint (M.graphPoint wN)
  basicConstraintBlock_nonsingular :
    IsUnit
      (M.basicBlock.transpose *
        (constraintJacobian
          M.constraint
          (M.graphPoint wN)).transpose)
  multiplierEquation :
    M.multiplierEquation objective wN lam

/-- A valid generalized-elimination stage remains valid when its ambient feasible set is enlarged
from `X` to `Y` with `X ⊆ Y`. -/
def GeneralizedEliminationStageValid.mono_feasibleSet
    {objective : EuclideanSpace ℝ (Fin n) → ℝ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))}
    {M : GeneralizedEliminationMethod n m}
    {wN : EuclideanSpace ℝ (Fin (n - m))} {lam : EuclideanSpace ℝ (Fin m)}
    (h : GeneralizedEliminationStageValid objective X M wN lam) (hXY : X ⊆ Y) :
    GeneralizedEliminationStageValid objective Y M wN lam :=
  ⟨hXY h.mem_feasibleSet, h.phiBar_differentiable, h.objective_differentiable,
    h.constraint_differentiable, h.basicConstraintBlock_nonsingular, h.multiplierEquation⟩

end EqualityConstrained
