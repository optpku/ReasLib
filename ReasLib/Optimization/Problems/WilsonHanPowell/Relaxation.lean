/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.WilsonHanPowell
public import ReasLib.Optimization.Constraints.MixedConstraint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxed Wilson–Han–Powell subproblems

The relaxed SQP model scales the constraint residual by a scalar θ in
the unit interval and adds the penalty σ (1 − θ)² to the quadratic
objective. Appending θ as one more direction coordinate gives a
Wilson–Han–Powell subproblem with the same feasibility and minimizers.

For solutions of the relaxed subproblem, increasing the penalty weight
weakly increases θ.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.WilsonHanPowellSubproblem.Relaxation

open ReasLib.Optimization.Constraints (mixedConstraintSet mem_mixedConstraintSet_iff)

variable {n m : ℕ}

/-- The relaxed linearized constraint vector `Aᵀ d + θ c` for a mixed SQP subproblem. -/
def constraintValue
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin A.transpose d + θ • c

/-- The `i`th relaxed constraint value is the `i`th coordinate of `Aᵀ d` plus `θ * c i`. -/
@[simp] theorem constraintValue_apply
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) (i : Fin m) :
    constraintValue c A d θ i =
      (Matrix.toEuclideanLin A.transpose d) i + θ * c i :=
  rfl

/-- The quadratic objective on a step `(d, θ)` adds the penalty `σ (1 - θ)^2` for relaxation. -/
def objective (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ
  | (d, θ) => dotProduct g d + (1 / 2 : ℝ) * dotProduct d (B.mulVec d) + σ * (1 - θ)^2

/-- At a direction `d` and relaxation coordinate `θ`, the objective is
`gᵀ d + (1 / 2) dᵀ B d + σ (1 - θ)^2`. -/
@[simp] theorem objective_apply
    (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    objective g B σ (d, θ) =
      dotProduct g d + (1 / 2 : ℝ) * dotProduct d (B.mulVec d) + σ * (1 - θ)^2 :=
  rfl

/-- The feasible pairs `(d, θ)` satisfy `0 ≤ θ ≤ 1` and have relaxed constraint values
in `mixedConstraintSet eqCount`. -/
def feasibleSet
    (eqCount : ℕ) (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {z | z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      constraintValue c A z.1 z.2 ∈ mixedConstraintSet eqCount}

/-- A pair is feasible exactly when its last coordinate is in `[0, 1]` and its relaxed
constraint vector vanishes on the equality block and is nonnegative on the inequality block. -/
@[simp] theorem mem_feasibleSet_iff
    (eqCount : ℕ) (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    z ∈ feasibleSet eqCount c A ↔
      z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        constraintValue c A z.1 z.2 ∈ mixedConstraintSet eqCount :=
  Iff.rfl

/-- Encode a relaxed step by appending its relaxation coordinate to the Euclidean direction. -/
def toDirection (z : EuclideanSpace ℝ (Fin n) × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc z.1 z.2

/-- Recover the Euclidean direction and relaxation coordinate from an augmented direction. -/
def ofDirection (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (WithLp.toLp 2 (Fin.init x), x (Fin.last n))

/-- Decoding an encoded step recovers both components of the original pair. -/
@[simp] theorem ofDirection_toDirection (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    ofDirection (toDirection z) = z := by
  rcases z with ⟨d, θ⟩
  simp [ofDirection, toDirection]

/-- Encoding the decoded pair recovers the entire augmented direction. -/
@[simp] theorem toDirection_ofDirection (x : Fin (n + 1) → ℝ) :
    toDirection (ofDirection x) = x := by
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [ofDirection, toDirection]
  | cast i =>
      simp [ofDirection, toDirection, Fin.init]

private def augmentedMatrix
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    Fin.lastCases
      (Fin.lastCases (2 * σ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ B i' j') j)
      i

private def eqIndex
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) : Fin eqCount → Fin m :=
  fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hEqCount⟩

private def ineqIndex
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) : Fin (m - eqCount) → Fin m :=
  fun i ↦ ⟨eqCount + i.1, by
    have hi := Nat.add_lt_add_left i.2 eqCount
    simpa [Nat.add_sub_of_le hEqCount, Nat.add_assoc, Nat.add_left_comm] using hi⟩

/-- Augment the quadratic objective by the block diagonal matrix with blocks `B` and `2σ`
and the linear coefficient `(g, -2σ)`. When `eqCount ≤ m`, the first `eqCount`
relaxed affine residuals form the equality block. The remaining residuals form the
inequality block together with `θ` and `1 - θ`, in that order. -/
@[no_expose] def augment
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    WilsonHanPowellSubproblem (n + 1) eqCount (m - eqCount + 2) where
  B := augmentedMatrix B σ
  g := Fin.snoc g (-2 * σ)
  Aeq := fun i ↦
    Fin.snoc (fun j ↦ A j (eqIndex eqCount hEqCount i))
      (c (eqIndex eqCount hEqCount i))
  ceq := 0
  Aineq := fun i ↦
    Fin.lastCases
      (Fin.snoc (fun _ ↦ 0) (-1))
      (fun i' ↦
        Fin.lastCases
          (Fin.snoc (fun _ ↦ 0) 1)
          (fun j ↦
            Fin.snoc (fun k ↦ A k (ineqIndex eqCount hEqCount j))
              (c (ineqIndex eqCount hEqCount j)))
          i')
      i
  cineq := Fin.lastCases 1 (fun i ↦ Fin.lastCases 0 (fun _ ↦ 0) i)

private theorem dotProduct_toDirection
    (d d' : EuclideanSpace ℝ (Fin n)) (θ θ' : ℝ) :
    dotProduct (toDirection (d, θ)) (toDirection (d', θ')) =
      dotProduct d d' + θ * θ' := by
  simp [toDirection, dotProduct, Fin.sum_univ_castSucc]

/-- The augmented matrix acts by `B` on the original coordinates and by `2σ` on the last. -/
private theorem augmentedMatrix_mulVec
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    (augmentedMatrix B σ).mulVec (toDirection (d, θ)) =
      Fin.snoc (B.mulVec d) (2 * σ * θ) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [augmentedMatrix, Matrix.mulVec, dotProduct, toDirection,
        Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
        mul_left_comm, mul_comm]
  | cast i =>
      simp [augmentedMatrix, Matrix.mulVec, dotProduct, toDirection,
        Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]

/-- The objective on pairs equals the augmented objective on encoded directions plus `σ`. -/
theorem objective_eq_augment_add
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    objective g B σ z =
      (augment eqCount hEqCount c g A B σ).objective
          (toDirection z) + σ := by
  rcases z with ⟨d, θ⟩
  rw [objective_apply, WilsonHanPowellSubproblem.objective]
  simp only [augment, one_div]
  rw [augmentedMatrix_mulVec B σ d θ]
  have hg :
      Fin.snoc g.ofLp (-2 * σ) = toDirection (g, -2 * σ) := rfl
  have hb :
      Fin.snoc (B.mulVec d.ofLp) (2 * σ * θ) =
        toDirection (WithLp.toLp 2 (B.mulVec d), 2 * σ * θ) := rfl
  rw [hg, hb]
  rw [dotProduct_toDirection g d (-2 * σ) θ]
  rw [dotProduct_toDirection d (WithLp.toLp 2 (B.mulVec d)) θ (2 * σ * θ)]
  ring

/-- Each equality row evaluates to the relaxed residual at the corresponding initial index. -/
private theorem augment_eq_row
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) (i : Fin eqCount) :
    ((augment eqCount hEqCount c g A B σ).Aeq.mulVec
        (toDirection (d, θ))) i +
      (augment eqCount hEqCount c g A B σ).ceq i =
        constraintValue c A d θ (eqIndex eqCount hEqCount i) := by
  rw [constraintValue_apply, Matrix.toLpLin_apply]
  simp [augment, Matrix.mulVec, dotProduct, toDirection, Fin.sum_univ_castSucc]
  ring

/-- Each original inequality row evaluates to the relaxed residual at its index after the equality block. -/
private theorem augment_ineq_row
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) (i : Fin (m - eqCount)) :
    ((augment eqCount hEqCount c g A B σ).Aineq.mulVec
        (toDirection (d, θ))) i.castSucc.castSucc +
      (augment eqCount hEqCount c g A B σ).cineq i.castSucc.castSucc =
        constraintValue c A d θ
          (ineqIndex eqCount hEqCount i) := by
  rw [constraintValue_apply, Matrix.toLpLin_apply]
  simp [augment, Matrix.mulVec, dotProduct, toDirection, Fin.sum_univ_castSucc]
  ring

/-- The penultimate inequality residual is the relaxation coordinate `θ`. -/
private theorem augment_lower_row
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ((augment eqCount hEqCount c g A B σ).Aineq.mulVec
        (toDirection (d, θ))) (Fin.castSucc (Fin.last (m - eqCount))) +
      (augment eqCount hEqCount c g A B σ).cineq
        (Fin.castSucc (Fin.last (m - eqCount))) =
        θ := by
  simp [augment, Matrix.mulVec, dotProduct,
    toDirection, Fin.sum_univ_castSucc]

/-- The last inequality residual is `1 - θ`. -/
private theorem augment_upper_row
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ((augment eqCount hEqCount c g A B σ).Aineq.mulVec
        (toDirection (d, θ))) (Fin.last (m - eqCount + 1)) +
      (augment eqCount hEqCount c g A B σ).cineq
        (Fin.last (m - eqCount + 1)) =
        1 - θ := by
  simp [augment, Matrix.mulVec, dotProduct, toDirection, Fin.sum_univ_castSucc,
    sub_eq_add_neg, add_comm]

/-- An encoded direction is feasible for the augmented problem exactly when the pair is feasible. -/
theorem mem_augment_feasibleSet_iff
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    toDirection z ∈ (augment eqCount hEqCount c g A B σ).feasibleSet ↔
      z ∈ feasibleSet eqCount c A := by
  -- Unfold feasibility and translate the augmented residuals coordinatewise.
  rcases z with ⟨d, θ⟩
  rw [WilsonHanPowellSubproblem.mem_feasibleSet_iff, mem_feasibleSet_iff eqCount c A (d, θ),
    mem_mixedConstraintSet_iff]
  constructor
  · intro hz
    rcases hz with ⟨hEq, hIneq⟩
    refine ⟨?_, ?_⟩
    · refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · have hθ :=
          hIneq (Fin.castSucc (Fin.last (m - eqCount)))
        rwa [augment_lower_row eqCount hEqCount c g A B σ d θ] at hθ
      · have hθ :=
          hIneq (Fin.last (m - eqCount + 1))
        rw [augment_upper_row eqCount hEqCount c g A B σ d θ] at hθ
        linarith
    · constructor
      · intro j hj
        let iEq : Fin eqCount := ⟨j.1, hj⟩
        have hcoord :
            ((augment eqCount hEqCount c g A B σ).Aeq.mulVec
                (toDirection (d, θ))) iEq +
              (augment eqCount hEqCount c g A B σ).ceq iEq = 0 := by
          exact congrFun hEq iEq
        have hidx : eqIndex eqCount hEqCount iEq = j := Fin.ext rfl
        rw [← hidx, ← augment_eq_row eqCount hEqCount c g A B σ d θ iEq]
        exact hcoord
      · intro j hj
        let iIneq : Fin (m - eqCount) := ⟨j.1 - eqCount, Nat.sub_lt_sub_right hj j.2⟩
        have hidx : ineqIndex eqCount hEqCount iIneq = j :=
          Fin.ext (Nat.add_sub_of_le hj)
        rw [← hidx, ← augment_ineq_row eqCount hEqCount c g A B σ d θ iIneq]
        exact hIneq iIneq.castSucc.castSucc
  · intro hz
    rcases hz with ⟨hθ, hFeas⟩
    rcases Set.mem_Icc.mp hθ with ⟨hθ0, hθ1⟩
    rcases hFeas with ⟨hEq, hIneq⟩
    refine ⟨?_, ?_⟩
    · funext i
      rw [Pi.add_apply, Pi.zero_apply, augment_eq_row eqCount hEqCount c g A B σ d θ i]
      exact hEq (eqIndex eqCount hEqCount i) i.2
    · intro i
      cases i using Fin.lastCases with
      | last =>
          rw [augment_upper_row eqCount hEqCount c g A B σ d θ]
          exact sub_nonneg.mpr hθ1
      | cast i =>
          cases i using Fin.lastCases with
          | last =>
              rw [augment_lower_row eqCount hEqCount c g A B σ d θ]
              exact hθ0
          | cast j =>
              rw [augment_ineq_row eqCount hEqCount c g A B σ d θ j]
              exact hIneq (ineqIndex eqCount hEqCount j) (Nat.le_add_right eqCount j.1)

/-- Global minimality on the augmented feasible set agrees with global minimality on feasible pairs. -/
private theorem isMinOn_augment_iff
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    IsMinOn
        (augment eqCount hEqCount c g A B σ).objective
        (augment eqCount hEqCount c g A B σ).feasibleSet
        (toDirection z) ↔
      IsMinOn (objective g B σ) (feasibleSet eqCount c A) z := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h z' hz'
    have hz'' :
        toDirection z' ∈
          (augment eqCount hEqCount c g A B σ).feasibleSet :=
      (mem_augment_feasibleSet_iff eqCount hEqCount c g A B σ z').2 hz'
    have hle := h (toDirection z') hz''
    have hzEq := objective_eq_augment_add eqCount hEqCount c g A B σ z
    have hz'Eq := objective_eq_augment_add eqCount hEqCount c g A B σ z'
    linarith
  · intro h x hx
    let z' := ofDirection x
    have hxmem :
        x ∈ (augment eqCount hEqCount c g A B σ).feasibleSet :=
      hx
    have hx' :
        toDirection z' ∈
          (augment eqCount hEqCount c g A B σ).feasibleSet := by
      simpa [z'] using hxmem
    have hz' :
        z' ∈ feasibleSet eqCount c A :=
      (mem_augment_feasibleSet_iff eqCount hEqCount c g A B σ z').1 hx'
    have hle := h z' hz'
    have hzEq := objective_eq_augment_add eqCount hEqCount c g A B σ z
    have hz'Eq := objective_eq_augment_add eqCount hEqCount c g A B σ z'
    have hle' : objective g B σ z ≤ objective g B σ z' := by
      linarith
    have hleOwner :
        (augment eqCount hEqCount c g A B σ).objective
            (toDirection z) ≤
          (augment eqCount hEqCount c g A B σ).objective
            (toDirection z') := by
      linarith
    simpa [z'] using hleOwner

/-- An encoded step solves the augmented problem exactly when the pair is feasible and
globally minimizes the relaxed objective on the feasible set of pairs. -/
theorem augment_isSolution_iff
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    (augment eqCount hEqCount c g A B σ).IsSolution
        (toDirection z) ↔
      z ∈ feasibleSet eqCount c A ∧
        IsMinOn (objective g B σ) (feasibleSet eqCount c A) z := by
  rw [WilsonHanPowellSubproblem.isSolution_iff]
  rw [mem_augment_feasibleSet_iff eqCount hEqCount c g A B σ z,
    isMinOn_augment_iff eqCount hEqCount c g A B σ z]

/-- If the selected pair `(d σ, θ σ)` solves the augmented subproblem at both weights
`σ₁ ≤ σ₂`, its relaxation coordinates satisfy `θ σ₁ ≤ θ σ₂`. -/
theorem theta_le_of_isSolution
    (eqCount : ℕ) (hEqCount : eqCount ≤ m) (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → ℝ)
    {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hsol₁ :
      (augment eqCount hEqCount c g A B σ₁).IsSolution
        (toDirection (d σ₁, θ σ₁)))
    (hsol₂ :
      (augment eqCount hEqCount c g A B σ₂).IsSolution
        (toDirection (d σ₂, θ σ₂))) :
    θ σ₁ ≤ θ σ₂ := by
  -- If the penalties coincide, the two function values coincide as well.
  by_cases hEq : σ₁ = σ₂
  · simp [hEq]
  have hσlt : σ₁ < σ₂ := lt_of_le_of_ne hσ hEq
  -- Rewrite both solution hypotheses onto the common feasible set of pairs.
  rcases (augment_isSolution_iff
      eqCount hEqCount c g A B σ₁ (d σ₁, θ σ₁)).1 hsol₁ with ⟨hz₁, hmin₁⟩
  rcases (augment_isSolution_iff
      eqCount hEqCount c g A B σ₂ (d σ₂, θ σ₂)).1 hsol₂ with ⟨hz₂, hmin₂⟩
  rcases (mem_feasibleSet_iff eqCount c A (d σ₁, θ σ₁)).1 hz₁ with ⟨hθ₁, _⟩
  rcases (mem_feasibleSet_iff eqCount c A (d σ₂, θ σ₂)).1 hz₂ with ⟨hθ₂, _⟩
  rcases Set.mem_Icc.mp hθ₁ with ⟨hθ₁_nonneg, hθ₁_le⟩
  rcases Set.mem_Icc.mp hθ₂ with ⟨hθ₂_nonneg, hθ₂_le⟩
  have hθ₁_nonneg' : 0 ≤ θ σ₁ := by simpa using hθ₁_nonneg
  have hθ₁_le' : θ σ₁ ≤ 1 := by simpa using hθ₁_le
  have hθ₂_nonneg' : 0 ≤ θ σ₂ := by simpa using hθ₂_nonneg
  have hθ₂_le' : θ σ₂ ≤ 1 := by simpa using hθ₂_le
  -- Compare each minimizer against the other feasible point.
  have h12 := (isMinOn_iff.mp hmin₁) (d σ₂, θ σ₂) hz₂
  have h21 := (isMinOn_iff.mp hmin₂) (d σ₁, θ σ₁) hz₁
  rw [objective_apply, objective_apply] at h12
  rw [objective_apply, objective_apply] at h21
  have hOne₁ : 0 ≤ 1 - θ σ₁ := by
    linarith
  have hOne₂ : 0 ≤ 1 - θ σ₂ := by
    linarith
  -- Summing the two optimality inequalities isolates the penalty terms.
  have hpenalty :
      σ₁ * (1 - θ σ₁)^2 + σ₂ * (1 - θ σ₂)^2 ≤
        σ₁ * (1 - θ σ₂)^2 + σ₂ * (1 - θ σ₁)^2 := by
    nlinarith [h12, h21]
  have hσ' : 0 < σ₂ - σ₁ := sub_pos.mpr hσlt
  have hmul : (σ₂ - σ₁) * (1 - θ σ₂)^2 ≤ (σ₂ - σ₁) * (1 - θ σ₁)^2 := by
    nlinarith only [hpenalty]
  have hp : (1 - θ σ₂)^2 ≤ (1 - θ σ₁)^2 :=
    le_of_mul_le_mul_left hmul hσ'
  have hcomp : 1 - θ σ₂ ≤ 1 - θ σ₁ :=
    (sq_le_sq₀ hOne₂ hOne₁).1 hp
  linarith

end ReasLib.Optimization.WilsonHanPowellSubproblem.Relaxation
