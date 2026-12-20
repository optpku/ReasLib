/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Data.EReal.Infimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separable minimization with linear equality constraints

A block vector minimizes a sum of block objectives subject to a shared linear
equality. At a fixed multiplier the Lagrangian splits into independent block
objectives. Given a Kuhn–Tucker multiplier, a feasible vector is optimal exactly
when each block minimizes its corresponding objective.

The dual function is the linear multiplier term minus the sum of Fenchel
conjugates evaluated at the negative transposed block maps. The module proves
weak duality and characterizes Kuhn–Tucker multipliers by dual maximization
when such a multiplier exists.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 28.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SeparableEquality

noncomputable section

/-- A block vector with block dimensions `n k`. -/
@[reducible] def BlockVector : (s : ℕ) → (Fin s → ℕ) → Type :=
  fun s n => (k : Fin s) → Fin (n k) → ℝ

/-- The separable primal objective of a decomposition problem. -/
def primalObjective : {s : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        BlockVector s n → ℝ :=
  fun {s} n f0 x => ∑ k, f0 k (x k)

/-- The equality-constraint value attached to a block vector in a decomposition problem. -/
def constraintValue : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
        BlockVector s n → Fin m → ℝ :=
  fun {s m} n A x i => ∑ k, (A k).mulVec (x k) i

/-- The `k`th coordinate objective obtained from the decomposition Lagrangian at a fixed
multiplier vector. -/
def coordinateObjective : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (k : Fin s) → (Fin (n k) → ℝ) → ℝ :=
  fun {s m} n f0 A lambda k xk => f0 k xk + ∑ i, lambda i * (A k).mulVec xk i

/-- The set of minimizers of the coordinate objective `coordinateObjective n f0 A
lambda k` attached to a decomposition problem. -/
def coordinateMinimizerSet : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (k : Fin s) → Set (Fin (n k) → ℝ) :=
  fun {s m} n f0 A lambda k =>
    {xk |
      ∀ yk : Fin (n k) → ℝ,
        coordinateObjective n f0 A lambda k xk ≤
          coordinateObjective n f0 A lambda k yk}

/-- A block minimizes its coordinate objective when its value is at most that of every
competing block at the same multiplier. -/
theorem mem_coordinateMinimizerSet_iff
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (lambda : Fin m → ℝ) (k : Fin s) (xk : Fin (n k) → ℝ) :
    xk ∈ coordinateMinimizerSet n f0 A lambda k ↔
      ∀ yk : Fin (n k) → ℝ,
        coordinateObjective n f0 A lambda k xk ≤ coordinateObjective n f0 A lambda k yk :=
  Iff.rfl

/-- The Lagrangian of the separable equality-constrained decomposition problem. -/
def lagrangian : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → BlockVector s n → ℝ :=
  fun {s m} n f0 A a lambda x =>
    primalObjective n f0 x +
      ∑ i, lambda i * (constraintValue n A x i - a i)

/-- The extended primal objective equals the primal objective on feasible block vectors and `⊤`
otherwise. -/
noncomputable def extendedPrimalObjective : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → BlockVector s n → EReal :=
  fun {s m} n f0 A a x =>
    if constraintValue n A x = a then
      (primalObjective n f0 x : EReal)
    else ⊤

/-- A multiplier vector is a decomposition Kuhn--Tucker vector when the dual value and the
extended primal infimum coincide at a common real value. -/
def IsKuhnTuckerVector : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → Prop :=
  fun {s m} n f0 A a lambda =>
    ∃ v : ℝ,
      sInf (Set.range fun x => (lagrangian n f0 A a lambda x : EReal)) = (v : EReal) ∧
        sInf (Set.range fun x => extendedPrimalObjective n f0 A a x) = (v : EReal)

/-- A decomposition-program Kuhn--Tucker vector is a Kuhn--Tucker vector for convex block
objectives. -/
def IsConvexKuhnTuckerVector : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → Prop :=
  fun {s m} n f0 A a lambda =>
    (∀ k : Fin s, ConvexOn ℝ Set.univ (f0 k)) ∧
      IsKuhnTuckerVector n f0 A a lambda

/-- A block vector is optimal for the separable equality-constrained problem when it is feasible
and minimizes `primalObjective n f0` among all feasible block vectors. -/
def IsOptimalSolution : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → BlockVector s n → Prop :=
  fun {s m} n f0 A a x =>
    constraintValue n A x = a ∧
      ∀ y : BlockVector s n,
        constraintValue n A y = a →
          primalObjective n f0 x ≤ primalObjective n f0 y

/-- The separable Lagrangian splits into the constant term
`-⟪a, lambda⟫` plus the sum of coordinate objectives. -/
theorem lagrangian_eq_shift_add_sum
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ) (x : BlockVector s n) :
    lagrangian n f0 A a lambda x =
      -(dotProduct a lambda) + ∑ k, coordinateObjective n f0 A lambda k (x k) := by
  -- Expand the Lagrangian and separate the fixed `-⟪a, lambda⟫` term from the blockwise terms.
  unfold lagrangian primalObjective constraintValue
    coordinateObjective
  have hConstraintPart :
      ∑ i : Fin m, lambda i * (∑ k : Fin s, (A k).mulVec (x k) i - a i) =
        (∑ i : Fin m, ∑ k : Fin s, lambda i * (A k).mulVec (x k) i) -
          ∑ i : Fin m, lambda i * a i := by
    calc
      ∑ i : Fin m, lambda i * (∑ k : Fin s, (A k).mulVec (x k) i - a i)
          = ∑ i : Fin m, ((∑ k : Fin s, lambda i * (A k).mulVec (x k) i) - lambda i * a i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [mul_sub, Finset.mul_sum]
      _ =
          (∑ i : Fin m, ∑ k : Fin s, lambda i * (A k).mulVec (x k) i) -
            ∑ i : Fin m, lambda i * a i := by
              rw [Finset.sum_sub_distrib]
  calc
    (∑ k : Fin s, f0 k (x k)) +
        ∑ i : Fin m, lambda i * (∑ k : Fin s, (A k).mulVec (x k) i - a i)
      =
        (∑ k : Fin s, f0 k (x k)) +
          ((∑ i : Fin m, ∑ k : Fin s, lambda i * (A k).mulVec (x k) i) -
            ∑ i : Fin m, lambda i * a i) := by
              rw [hConstraintPart]
    _ =
        (∑ k : Fin s, f0 k (x k)) +
          ((∑ k : Fin s, ∑ i : Fin m, lambda i * (A k).mulVec (x k) i) -
            ∑ i : Fin m, lambda i * a i) := by
              rw [Finset.sum_comm]
    _ =
        -(∑ i : Fin m, a i * lambda i) +
          ((∑ k : Fin s, f0 k (x k)) +
            ∑ k : Fin s, ∑ i : Fin m, lambda i * (A k).mulVec (x k) i) := by
              simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm]
    _ =
        -(∑ i : Fin m, a i * lambda i) +
          ∑ k : Fin s, (f0 k (x k) + ∑ i : Fin m, lambda i * (A k).mulVec (x k) i) := by
              rw [← Finset.sum_add_distrib]
    _ =
        -(dotProduct a lambda) +
          ∑ k : Fin s, coordinateObjective n f0 A lambda k (x k) := by
              simp [dotProduct, coordinateObjective, mul_comm]

/-- On a feasible block vector, the Lagrangian equals the primal
objective. -/
theorem lagrangian_eq_primalObjective_of_feasible
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ) {x : BlockVector s n}
    (hx : constraintValue n A x = a) :
    lagrangian n f0 A a lambda x = primalObjective n f0 x := by
  -- Feasibility makes every equality-constraint residual vanish.
  unfold lagrangian
  rw [hx]
  simp

/-- At a Kuhn–Tucker multiplier, every optimal block vector minimizes the Lagrangian. -/
theorem lagrangian_minimal_of_optimalSolution
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ) {x : BlockVector s n}
    (hx : IsOptimalSolution n f0 A a x)
    (hKT : IsKuhnTuckerVector n f0 A a lambda) :
    ∀ y : BlockVector s n,
      lagrangian n f0 A a lambda x ≤ lagrangian n f0 A a lambda y := by
  rcases hx with ⟨hxFeas, hxOpt⟩
  rcases hKT with ⟨v, hvLag, hvPrimal⟩
  -- Optimality among feasible points shows that `x` minimizes the extended primal objective.
  have hxExtendedEq :
      extendedPrimalObjective n f0 A a x = (v : EReal) := by
    apply le_antisymm
    · calc
        extendedPrimalObjective n f0 A a x ≤
            sInf (Set.range fun z => extendedPrimalObjective n f0 A a z) := by
              refine le_sInf ?_
              rintro _ ⟨z, rfl⟩
              by_cases hzFeas : constraintValue n A z = a
              · -- On feasible competitors, primal optimality gives the comparison.
                simp [extendedPrimalObjective, hxFeas, hzFeas]
                exact_mod_cast hxOpt z hzFeas
              · -- Infeasible competitors contribute `⊤`.
                simp [extendedPrimalObjective, hxFeas, hzFeas]
        _ = (v : EReal) := hvPrimal
    · calc
        (v : EReal) =
            sInf (Set.range fun z => extendedPrimalObjective n f0 A a z) :=
              hvPrimal.symm
        _ ≤ extendedPrimalObjective n f0 A a x := by
              exact sInf_le ⟨x, rfl⟩
  -- The common Kuhn--Tucker value is also the Lagrangian value at the optimal feasible point.
  have hxLagEq :
      (lagrangian n f0 A a lambda x : EReal) = (v : EReal) := by
    calc
      (lagrangian n f0 A a lambda x : EReal) =
          (primalObjective n f0 x : EReal) := by
            exact_mod_cast
              lagrangian_eq_primalObjective_of_feasible
                n f0 A a lambda hxFeas
      _ = extendedPrimalObjective n f0 A a x := by
            simp [extendedPrimalObjective, hxFeas]
      _ = (v : EReal) := hxExtendedEq
  intro y
  -- Compare `L(x)` to the infimum of the Lagrangian range and then to `L(y)`.
  exact EReal.coe_le_coe_iff.mp <| by
    calc
      (lagrangian n f0 A a lambda x : EReal) = (v : EReal) := hxLagEq
      _ = sInf (Set.range fun z => (lagrangian n f0 A a lambda z : EReal)) :=
            hvLag.symm
      _ ≤ (lagrangian n f0 A a lambda y : EReal) := by
            exact sInf_le ⟨y, rfl⟩

/-- A global minimizer of the separated Lagrangian must minimize each
coordinate objective. -/
theorem mem_coordinateMinimizerSet_of_lagrangian_minimal
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ) {x : BlockVector s n}
    (hmin :
      ∀ y : BlockVector s n,
        lagrangian n f0 A a lambda x ≤ lagrangian n f0 A a lambda y) :
    ∀ k : Fin s, x k ∈ coordinateMinimizerSet n f0 A lambda k := by
  intro k
  intro yk
  classical
  let g : Fin s → ℝ := fun j => coordinateObjective n f0 A lambda j (x j)
  let y : BlockVector s n := Function.update x k yk
  have hyMin :
      lagrangian n f0 A a lambda x ≤ lagrangian n f0 A a lambda y :=
    hmin y
  have hsumX :
      ∑ j : Fin s, coordinateObjective n f0 A lambda j (x j) =
        g k + Finset.sum (Finset.univ.erase k) g := by
    -- Split the finite sum into the `k` summand plus the unchanged tail.
    simpa [g, add_comm] using
      (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin s))) (a := k) (f := g)
        (Finset.mem_univ k)).symm
  have hfun :
      (fun j : Fin s => coordinateObjective n f0 A lambda j (y j)) =
        Function.update g k (coordinateObjective n f0 A lambda k yk) := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp [g, y]
    · simp [g, y, Function.update, hj]
  have hsumY :
      ∑ j : Fin s, coordinateObjective n f0 A lambda j (y j) =
        coordinateObjective n f0 A lambda k yk +
          Finset.sum (Finset.univ.erase k) g := by
    -- Only the `k`th summand changes under the block update.
    have hmem : k ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ k
    have hsdiff :
        (Finset.univ \ {k} : Finset (Fin s)) = (Finset.univ.erase k) := by
      simpa using (Finset.sdiff_singleton_eq_erase k (Finset.univ : Finset (Fin s)))
    calc
      ∑ j : Fin s, coordinateObjective n f0 A lambda j (y j)
          = Finset.univ.sum (Function.update g k
              (coordinateObjective n f0 A lambda k yk)) := by
                simp [hfun]
      _ =
          coordinateObjective n f0 A lambda k yk +
            Finset.sum (Finset.univ.erase k) g := by
              simpa [hsdiff] using
                (Finset.sum_update_of_mem hmem (f := g)
                  (b := coordinateObjective n f0 A lambda k yk))
  -- Rewrite both Lagrangians in separated form and cancel the unchanged summands.
  rw [lagrangian_eq_shift_add_sum
        n f0 A a lambda x,
      lagrangian_eq_shift_add_sum
        n f0 A a lambda y] at hyMin
  rw [hsumX, hsumY] at hyMin
  linarith

/-- Feasible block vectors whose coordinates minimize the separated
coordinate objectives are optimal. -/
theorem isOptimalSolution_of_coordinatewise_minimal
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ) {x : BlockVector s n}
    (hxMin : ∀ k : Fin s, x k ∈ coordinateMinimizerSet n f0 A lambda k)
    (hxFeas : constraintValue n A x = a) :
    IsOptimalSolution n f0 A a x := by
  refine ⟨hxFeas, ?_⟩
  intro y hyFeas
  -- Sum the coordinatewise minimizing inequalities over all blocks.
  have hCoordSum :
      ∑ k : Fin s, coordinateObjective n f0 A lambda k (x k) ≤
        ∑ k : Fin s, coordinateObjective n f0 A lambda k (y k) := by
    exact Finset.sum_le_sum (fun k hk => hxMin k (y k))
  have hLag :
      lagrangian n f0 A a lambda x ≤ lagrangian n f0 A a lambda y := by
    -- After separating the Lagrangian, both sides differ only by the summed coordinate terms.
    rw [lagrangian_eq_shift_add_sum
          n f0 A a lambda x,
        lagrangian_eq_shift_add_sum
          n f0 A a lambda y]
    linarith
  -- Feasibility turns the Lagrangian comparison back into primal optimality.
  calc
    primalObjective n f0 x = lagrangian n f0 A a lambda x :=
      (lagrangian_eq_primalObjective_of_feasible
        n f0 A a lambda hxFeas).symm
    _ ≤ lagrangian n f0 A a lambda y := hLag
    _ = primalObjective n f0 y :=
      lagrangian_eq_primalObjective_of_feasible
        n f0 A a lambda hyFeas

/-- For convex block objectives `f0` and a Kuhn–Tucker multiplier `lambda`, the primal optima
are exactly the feasible block vectors whose coordinates minimize the corresponding coordinate
objectives at `lambda`. -/
theorem optimalSolutionSet_eq_coordinateMinimizerSet
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a lambda : Fin m → ℝ)
    (hsetup : IsConvexKuhnTuckerVector n f0 A a lambda) :
    {x | IsOptimalSolution n f0 A a x} =
      {x |
        (∀ k : Fin s, x k ∈ coordinateMinimizerSet n f0 A lambda k) ∧
          constraintValue n A x = a} := by
  ext x
  constructor
  · intro hx
    rcases hsetup with ⟨_hconvex, hKT⟩
    have hxFeas : constraintValue n A x = a := hx.1
    -- Optimal solutions globally minimize the fixed-multiplier Lagrangian.
    have hLagMin :
        ∀ y : BlockVector s n,
          lagrangian n f0 A a lambda x ≤ lagrangian n f0 A a lambda y :=
      lagrangian_minimal_of_optimalSolution n f0 A a lambda hx hKT
    -- Varying one block at a time forces each block to minimize its separated coordinate term.
    exact ⟨mem_coordinateMinimizerSet_of_lagrangian_minimal
      n f0 A a lambda hLagMin, hxFeas⟩
  · rintro ⟨hxMin, hxFeas⟩
    -- Sum the blockwise inequalities and use feasibility to recover the primal objective.
    exact
      isOptimalSolution_of_coordinatewise_minimal
        n f0 A a lambda hxMin hxFeas

/-- The dual function is the extended-real infimum of the Lagrangian over all block vectors. -/
noncomputable def dualFunction : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → EReal :=
  fun {s m} n f0 A a uStar =>
    sInf (Set.range fun x => (lagrangian n f0 A a uStar x : EReal))

/-- The dual penalty is the pairing of `a` with the multiplier plus the sum of the block
Fenchel conjugates evaluated at the negatives of the transposed matrix images of the multiplier. -/
noncomputable def dualPenalty : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → EReal :=
  fun {s m} n f0 A a uStar =>
    ((dotProduct a uStar : ℝ) : EReal) +
      ∑ k : Fin s,
        ERealConvex.fenchelConjugate (fun xk => (f0 k xk : EReal))
          (fun j => -((A k).transpose.mulVec uStar j))

/-- A minimizer of the explicit decomposition dual penalty. -/
def IsDualPenaltyMinimizer : {s m : ℕ} →
    (n : Fin s → ℕ) →
      ((k : Fin s) → (Fin (n k) → ℝ) → ℝ) →
        ((k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ) →
          (Fin m → ℝ) → (Fin m → ℝ) → Prop :=
  fun {s m} n f0 A a uStar =>
    ∀ vStar : Fin m → ℝ,
      dualPenalty n f0 A a uStar ≤ dualPenalty n f0 A a vStar

/-- The separable Lagrangian is the constant shift `-⟪a, uStar⟫` plus the block objectives
tilted by dot products against `Aₖᵀ uStar`. -/
theorem lagrangian_eq_shift_add_sum_transpose
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : (k : Fin s) → (Fin (n k) → ℝ) → ℝ)
    (A : (k : Fin s) → Matrix (Fin m) (Fin (n k)) ℝ)
    (a uStar : Fin m → ℝ) (x : BlockVector s n) :
    lagrangian n f0 A a uStar x =
      -(dotProduct a uStar) +
        ∑ k : Fin s, (f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar)) := by
  unfold lagrangian primalObjective constraintValue
  calc
    (∑ k : Fin s, f0 k (x k)) +
          ∑ i : Fin m, uStar i * ((∑ k : Fin s, (A k).mulVec (x k) i) - a i)
        = (∑ k : Fin s, f0 k (x k)) +
            (((fun i : Fin m => ∑ k : Fin s, (A k).mulVec (x k) i) ⬝ᵥ uStar) -
              a ⬝ᵥ uStar) := by
                congr 1
                simp [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
    _ = (∑ k : Fin s, f0 k (x k)) +
          ((∑ k : Fin s, (A k).mulVec (x k) ⬝ᵥ uStar) - a ⬝ᵥ uStar) := by
            congr 2
            rw [dotProduct]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            simp [dotProduct]
    _ = (∑ k : Fin s, f0 k (x k)) +
          ((∑ k : Fin s, x k ⬝ᵥ (A k).transpose.mulVec uStar) - a ⬝ᵥ uStar) := by
            apply congrArg (fun z : ℝ => (∑ k : Fin s, f0 k (x k)) + (z - a ⬝ᵥ uStar))
            apply Finset.sum_congr rfl
            intro k _
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = -(a ⬝ᵥ uStar) +
          ∑ k : Fin s, (f0 k (x k) + x k ⬝ᵥ (A k).transpose.mulVec uStar) := by
            rw [Finset.sum_add_distrib]
            ring

/-- At each multiplier, the dual function is the negative pairing with the right-hand side
minus the sum of the block Fenchel conjugates at the negative transposed multiplier images. -/
theorem dualFunction_eq_shift_sub_sum_conjugates
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) :
    ∀ uStar : Fin m → ℝ,
      dualFunction n f0 A a uStar =
        ((-(dotProduct a uStar) : ℝ) : EReal) -
          ∑ k : Fin s,
            ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
              (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)) := by
  intro uStar
  -- Expand the Lagrangian, pull out the finite constant `-⟪a,uStar⟫`, then rewrite each block infimum.
  unfold dualFunction
  rw [sInf_range]
  have hExpand :
      (⨅ x : BlockVector s n, (lagrangian n f0 A a uStar x : EReal)) =
        (⨅ x : BlockVector s n,
          (((-(dotProduct a uStar) : ℝ) : EReal) +
            ∑ k : Fin s,
              ((((f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar)) : ℝ) :
                EReal)))) := by
    apply iInf_congr
    intro x
    calc
      (lagrangian n f0 A a uStar x : EReal)
          = (((-(dotProduct a uStar) +
              ∑ k : Fin s,
                (f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar))) : ℝ) : EReal) := by
                exact_mod_cast
                  lagrangian_eq_shift_add_sum_transpose
                    n f0 A a uStar x
      _ = (((-(dotProduct a uStar) : ℝ) : EReal) +
            ∑ k : Fin s,
              ((((f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar)) : ℝ) :
                EReal))) := by
              rw [EReal.coe_add,
                ereal_coe_sum Finset.univ (fun k : Fin s =>
                    f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar))]
  rw [hExpand]
  let F : (BlockVector s n) → EReal := fun x =>
    ∑ k : Fin s, ((f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar) : ℝ) : EReal)
  have hShift : (⨅ x, ((-dotProduct a uStar : ℝ) : EReal) + F x) =
      ((-dotProduct a uStar : ℝ) : EReal) + ⨅ x, F x := by
    simpa only [add_comm] using (iInf_add_real_eq F (-dotProduct a uStar)).symm
  change (⨅ x, ((-dotProduct a uStar : ℝ) : EReal) + F x) = _
  rw [hShift]
  dsimp only [F]
  rw [iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness
    (fun k xk => ((f0 k xk + dotProduct xk ((A k).transpose.mulVec uStar) : ℝ) : EReal))
    (fun _ _ => EReal.coe_ne_bot _) (fun _ => ⟨0, EReal.coe_lt_top _⟩)]
  have hRewrite :
      ∑ k : Fin s,
        (⨅ xk : Fin (n k) → ℝ,
          ((((f0 k xk + dotProduct xk ((A k).transpose.mulVec uStar)) : ℝ) : EReal))) =
        ∑ k : Fin s,
          -ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
            (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg]
    apply iInf_congr
    intro xk
    change (↑(f0 k xk + dotProduct xk ((A k).transpose.mulVec uStar)) : EReal) =
      (f0 k xk : EReal) - (dotProduct xk (-((A k).transpose.mulVec uStar)) : ℝ)
    rw [← EReal.coe_sub, dotProduct_neg, sub_neg_eq_add]
  rw [hRewrite]
  have hFenchelNeBot (k : Fin s) :
      ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
        (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)) ≠ (⊥ : EReal) :=
    fenchelConjugate_ne_bot_of_exists_ne_top (n k) (fun xk => (f0 k xk : EReal))
      ⟨0, EReal.coe_ne_top _⟩ _
  rw [EReal.sum_neg_eq_neg_sum_of_ne_bot Finset.univ
    (fun k : Fin s =>
      ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
        (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)))
    (fun k _ => hFenchelNeBot k)]
  simp [sub_eq_add_neg]

/-- The explicit dual penalty is the pointwise negative of the dual function. -/
theorem dualPenalty_eq_neg_dualFunction
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) :
    ∀ uStar : Fin m → ℝ,
      dualPenalty n f0 A a uStar =
        - dualFunction n f0 A a uStar := by
  intro uStar
  -- Substitute the explicit conjugate formula for `g` and negate it.
  calc
    dualPenalty n f0 A a uStar
        = (((dotProduct a uStar : ℝ) : EReal) +
            ∑ k : Fin s,
              ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
                (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j))) := rfl
    _ = -((((-(dotProduct a uStar) : ℝ) : EReal) -
          ∑ k : Fin s,
            ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
              (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)))) := by
            rw [sub_eq_add_neg]
            have hneg :
                -((((-(dotProduct a uStar) : ℝ) : EReal)) +
                    -(∑ k : Fin s,
                      ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
                        (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)))) =
                  -((((-(dotProduct a uStar) : ℝ) : EReal)) : EReal) -
                    (-(∑ k : Fin s,
                      ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
                        (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j)))) := by
              exact EReal.neg_add (x := (((-(dotProduct a uStar) : ℝ) : EReal)))
                (y := -(∑ k : Fin s,
                  ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
                    (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j))))
                (Or.inl (by simp)) (Or.inl (by simp))
            rw [hneg]
            simp [sub_eq_add_neg]
    _ = - dualFunction n f0 A a uStar := by
          rw [dualFunction_eq_shift_sub_sum_conjugates
            n f0 A a uStar]

/-- The dual function never takes the value `⊤`, since the Lagrangian at the zero block
vector is finite. -/
theorem dualFunction_ne_top
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) (uStar : Fin m → ℝ) :
    dualFunction n f0 A a uStar ≠ ⊤ := by
  -- The zero block vector gives a finite Lagrangian value, so the infimum cannot be `⊤`.
  let zeroVec : BlockVector s n := fun _ _ => 0
  have hle :
      dualFunction n f0 A a uStar ≤
        (lagrangian n f0 A a uStar zeroVec : EReal) := by
    unfold dualFunction
    exact sInf_le ⟨zeroVec, rfl⟩
  have hfinite : (lagrangian n f0 A a uStar zeroVec : EReal) < ⊤ := by
    simp [zeroVec]
  intro hTop
  have : (⊤ : EReal) ≤ (lagrangian n f0 A a uStar zeroVec : EReal) := by
    rwa [hTop] at hle
  exact (not_lt_of_ge this) hfinite

/-- At any multiplier, the dual function is bounded above by the extended primal objective
at every block vector. -/
theorem dualFunction_le_extendedPrimalObjective
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ)
    (uStar : Fin m → ℝ) (x : BlockVector s n) :
    dualFunction n f0 A a uStar ≤
      extendedPrimalObjective n f0 A a x := by
  -- Compare the dual infimum to the particular primal slice at `x`.
  calc
    dualFunction n f0 A a uStar
        ≤ (lagrangian n f0 A a uStar x : EReal) := by
            unfold dualFunction
            exact sInf_le ⟨x, rfl⟩
    _ ≤ extendedPrimalObjective n f0 A a x := by
          by_cases hx : constraintValue n A x = a
          · -- On feasible points the Lagrangian equals the primal objective.
            rw [lagrangian_eq_primalObjective_of_feasible
              n f0 A a uStar hx]
            simp [extendedPrimalObjective, hx]
          · -- On infeasible points the extended objective is `⊤`.
            simp [extendedPrimalObjective, hx]

/-- A multiplier minimizes the explicit dual penalty exactly when its dual value attains
the supremum over all multipliers. -/
theorem dualPenaltyMinimizer_iff_dualFunctionMaximizer
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) (uStar : Fin m → ℝ) :
    IsDualPenaltyMinimizer n f0 A a uStar ↔
      dualFunction n f0 A a uStar =
        sSup (Set.range fun vStar : Fin m → ℝ =>
          dualFunction n f0 A a vStar) := by
  constructor
  · intro hMin
    -- A minimizer of `w = -g` makes every competing dual value lie below `g(uStar)`.
    apply le_antisymm
    · exact le_sSup ⟨uStar, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨vStar, rfl⟩
      have hv := hMin vStar
      rw [dualPenalty_eq_neg_dualFunction n f0 A a uStar,
        dualPenalty_eq_neg_dualFunction n f0 A a vStar] at hv
      exact EReal.neg_le_neg_iff.mp hv
  · intro hSup vStar
    -- Conversely, a maximizer of `g` minimizes the negated objective.
    rw [dualPenalty_eq_neg_dualFunction n f0 A a uStar,
      dualPenalty_eq_neg_dualFunction n f0 A a vStar]
    refine EReal.neg_le_neg_iff.mpr ?_
    calc
      dualFunction n f0 A a vStar
          ≤ sSup (Set.range fun wStar : Fin m → ℝ =>
              dualFunction n f0 A a wStar) := le_sSup ⟨vStar, rfl⟩
      _ = dualFunction n f0 A a uStar := hSup.symm

/-- If a Kuhn–Tucker multiplier exists, the Kuhn–Tucker multipliers are exactly the
multipliers attaining the supremum of the dual function. -/
theorem isKuhnTuckerVector_iff_dualFunctionMaximizer_of_exists
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ)
    (h_exists : ∃ u : Fin m → ℝ, IsKuhnTuckerVector n f0 A a u)
    (uStar : Fin m → ℝ) :
    IsKuhnTuckerVector n f0 A a uStar ↔
      dualFunction n f0 A a uStar =
        sSup (Set.range fun vStar : Fin m → ℝ =>
          dualFunction n f0 A a vStar) := by
  constructor
  · intro hKT
    rcases h_exists with ⟨u0, hKT0⟩
    rcases hKT with ⟨v, hvDual, hvPrimal⟩
    rcases hKT0 with ⟨v0, hv0Dual, hv0Primal⟩
    have hWeakLower :
        ∀ w : Fin m → ℝ,
          dualFunction n f0 A a w ≤ (v0 : EReal) := by
      intro w
      calc
        dualFunction n f0 A a w
            ≤ sInf (Set.range fun x => extendedPrimalObjective n f0 A a x) := by
                refine le_sInf ?_
                rintro _ ⟨x, rfl⟩
                exact
                  dualFunction_le_extendedPrimalObjective
                    n f0 A a w x
        _ = (v0 : EReal) := hv0Primal
    have hDualEq :
        dualFunction n f0 A a uStar = (v0 : EReal) := by
      calc
        dualFunction n f0 A a uStar = (v : EReal) := hvDual
        _ = sInf (Set.range fun x => extendedPrimalObjective n f0 A a x) :=
              hvPrimal.symm
        _ = (v0 : EReal) := hv0Primal
    have hSupLe :
        sSup (Set.range fun vStar : Fin m → ℝ => dualFunction n f0 A a vStar) ≤
          (v0 : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨w, rfl⟩
      exact hWeakLower w
    apply le_antisymm
    · exact le_sSup ⟨uStar, rfl⟩
    · calc
        sSup (Set.range fun vStar : Fin m → ℝ => dualFunction n f0 A a vStar)
            ≤ (v0 : EReal) := hSupLe
        _ = dualFunction n f0 A a uStar := hDualEq.symm
  · intro hSup
    rcases h_exists with ⟨u0, hKT0⟩
    rcases hKT0 with ⟨v0, hv0Dual, hv0Primal⟩
    have hWeakLower :
        ∀ w : Fin m → ℝ,
          dualFunction n f0 A a w ≤ (v0 : EReal) := by
      intro w
      calc
        dualFunction n f0 A a w
            ≤ sInf (Set.range fun x => extendedPrimalObjective n f0 A a x) := by
                refine le_sInf ?_
                rintro _ ⟨x, rfl⟩
                exact
                  dualFunction_le_extendedPrimalObjective
                    n f0 A a w x
        _ = (v0 : EReal) := hv0Primal
    have hSupEq :
        sSup (Set.range fun vStar : Fin m → ℝ => dualFunction n f0 A a vStar) =
          (v0 : EReal) := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨w, rfl⟩
        exact hWeakLower w
      · calc
          (v0 : EReal) = dualFunction n f0 A a u0 := hv0Dual.symm
          _ ≤ sSup (Set.range fun vStar : Fin m → ℝ =>
                dualFunction n f0 A a vStar) := le_sSup ⟨u0, rfl⟩
    refine ⟨v0, ?_, hv0Primal⟩
    calc
      dualFunction n f0 A a uStar =
          sSup (Set.range fun vStar : Fin m → ℝ =>
            dualFunction n f0 A a vStar) := hSup
      _ = (v0 : EReal) := hSupEq

/-- For real-valued convex block objectives, the explicit dual penalty satisfies the
two-point Jensen inequality for all nonnegative weights summing to one. -/
theorem dualPenalty_jensen
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) :
    (∀ k : Fin s, ConvexOn ℝ Set.univ (f0 k)) →
      (∀ (u v : Fin m → ℝ) {α β : ℝ},
        0 ≤ α → 0 ≤ β → α + β = 1 →
          dualPenalty n f0 A a (α • u + β • v) ≤
            (α : EReal) * dualPenalty n f0 A a u +
              (β : EReal) * dualPenalty n f0 A a v) := by
  intro _hconvex u v α β hα hβ hαβ
  let blockTerm (k : Fin s) (w : Fin m → ℝ) : EReal :=
    ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
      (fun j => -((A k).transpose.mulVec w j))
  have hblock_not_bot (k : Fin s) (w : Fin m → ℝ) : blockTerm k w ≠ (⊥ : EReal) :=
    fenchelConjugate_ne_bot_of_exists_ne_top (n k) (fun xk => (f0 k xk : EReal))
      ⟨0, EReal.coe_ne_top _⟩ _
  have hblock_jensen :
      ∀ k : Fin s,
        blockTerm k (α • u + β • v) ≤
          (α : EReal) * blockTerm k u + (β : EReal) * blockTerm k v := by
    intro k
    have hFenchel :
        ConvexFunctionOn (Set.univ : Set (Fin (n k) → ℝ))
          (ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))) := by
      simpa [ConvexFunction] using
        (fenchelConjugate_closedConvex (n := n k)
          (f := fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))).2
    let L : (Fin m → ℝ) →ₗ[ℝ] (Fin (n k) → ℝ) := - (A k).transpose.mulVecLin
    have hLinear (w : Fin m → ℝ) : L w = fun j => -((A k).transpose.mulVec w j) := by
      rw [show L w = -((A k).transpose.mulVecLin w) from rfl, Matrix.mulVecLin_apply]
      rfl
    have hPrecomp :
        ConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (blockTerm k) := by
      simpa only [blockTerm, hLinear] using
        convexFunctionOn_precomp_linearMap L
          (ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))) hFenchel
    let w : Fin 2 → ℝ := fun i => if i = 0 then α else β
    let z : Fin 2 → (Fin m → ℝ) := fun i => if i = 0 then u else v
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i <;> simp [w, hα, hβ]
    have hsum : (∑ i : Fin 2, w i) = 1 := by
      simp [w, Fin.sum_univ_two, hαβ]
    have hjensen :=
      (convexFunctionOn_univ_iff_jensen_inequality (f := blockTerm k)
        (hnotbot := hblock_not_bot k)).1 hPrecomp
    have hTwoPoint := hjensen 2 w z hw (by simpa using hsum)
    simpa [w, z, Fin.sum_univ_two] using hTwoPoint
  have hscale_sum :
      ∀ (t : ℝ) (ht : 0 ≤ t) (x : Fin m → ℝ),
        (t : EReal) * ∑ k : Fin s, blockTerm k x =
          ∑ k : Fin s, (t : EReal) * blockTerm k x := by
    intro t ht x
    exact EReal.mul_finset_sum_of_nonneg_of_ne_top _ (EReal.coe_nonneg.mpr ht)
      (EReal.coe_ne_top t) Finset.univ (fun k => blockTerm k x)
  have hsum_jensen :
      ∑ k : Fin s, blockTerm k (α • u + β • v) ≤
        (α : EReal) * ∑ k : Fin s, blockTerm k u +
          (β : EReal) * ∑ k : Fin s, blockTerm k v := by
    -- Summing the blockwise Jensen inequalities yields the Jensen inequality for the block sum.
    calc
      ∑ k : Fin s, blockTerm k (α • u + β • v)
          ≤ ∑ k : Fin s, ((α : EReal) * blockTerm k u + (β : EReal) * blockTerm k v) := by
              refine Finset.sum_le_sum ?_
              intro k hk
              exact hblock_jensen k
      _ = (α : EReal) * ∑ k : Fin s, blockTerm k u +
            (β : EReal) * ∑ k : Fin s, blockTerm k v := by
              rw [Finset.sum_add_distrib, hscale_sum α hα u, hscale_sum β hβ v]
  have hAffineEq :
      (((dotProduct a (α • u + β • v) : ℝ) : EReal)) =
        (α : EReal) * ((dotProduct a u : ℝ) : EReal) +
          (β : EReal) * ((dotProduct a v : ℝ) : EReal) := by
    -- The dot-product contribution is affine, so the two-point inequality is an equality here.
    calc
      (((dotProduct a (α • u + β • v) : ℝ) : EReal))
          = (((α * dotProduct a u + β * dotProduct a v : ℝ) : EReal)) := by
              congr 1
              simp [dotProduct_add, dotProduct_smul]
      _ = (α : EReal) * ((dotProduct a u : ℝ) : EReal) +
            (β : EReal) * ((dotProduct a v : ℝ) : EReal) := by
              simp [EReal.coe_add, EReal.coe_mul]
  have hPenalty (w : Fin m → ℝ) :
      dualPenalty n f0 A a w =
        ((dotProduct a w : ℝ) : EReal) + ∑ k : Fin s, blockTerm k w := rfl
  -- Combine the affine identity with the blockwise Jensen inequality and fold back to `w`.
  calc
    dualPenalty n f0 A a (α • u + β • v)
        = (((dotProduct a (α • u + β • v) : ℝ) : EReal) +
            ∑ k : Fin s, blockTerm k (α • u + β • v)) := hPenalty _
    _ ≤ ((α : EReal) * ((dotProduct a u : ℝ) : EReal) +
          (β : EReal) * ((dotProduct a v : ℝ) : EReal)) +
            ((α : EReal) * ∑ k : Fin s, blockTerm k u +
              (β : EReal) * ∑ k : Fin s, blockTerm k v) := by
                exact add_le_add (le_of_eq hAffineEq) hsum_jensen
    _ = (α : EReal) * dualPenalty n f0 A a u +
          (β : EReal) * dualPenalty n f0 A a v := by
            rw [hPenalty u, hPenalty v]
            have hαE : (0 : EReal) ≤ (α : EReal) := by
              exact (EReal.coe_nonneg).2 hα
            have hβE : (0 : EReal) ≤ (β : EReal) := by
              exact (EReal.coe_nonneg).2 hβ
            have hαdist :
                (α : EReal) * (((dotProduct a u : ℝ) : EReal) + ∑ k : Fin s, blockTerm k u) =
                  (α : EReal) * ((dotProduct a u : ℝ) : EReal) +
                    (α : EReal) * ∑ k : Fin s, blockTerm k u := by
              simpa using
                (EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α)
                  (((dotProduct a u : ℝ) : EReal)) (∑ k : Fin s, blockTerm k u))
            have hβdist :
                (β : EReal) * (((dotProduct a v : ℝ) : EReal) + ∑ k : Fin s, blockTerm k v) =
                  (β : EReal) * ((dotProduct a v : ℝ) : EReal) +
                    (β : EReal) * ∑ k : Fin s, blockTerm k v := by
              simpa using
                (EReal.left_distrib_of_nonneg_of_ne_top hβE (EReal.coe_ne_top β)
                  (((dotProduct a v : ℝ) : EReal)) (∑ k : Fin s, blockTerm k v))
            rw [hαdist, hβdist]
            simp only [add_assoc, add_left_comm, add_comm]

/-- The separable equality Lagrangian is a constant shift plus the sum of affine-tilted
block objectives, and its infimum is the same shift minus the sum of the block Fenchel
conjugates at the negative transposed multiplier images. For convex block objectives,
the explicit dual penalty satisfies Jensen’s inequality. If a Kuhn–Tucker multiplier
exists, the Kuhn–Tucker multipliers are exactly the minimizers of this penalty. -/
theorem dual_formulas
    {s m : ℕ} (n : Fin s → ℕ)
    (f0 : ∀ k : Fin s, (Fin (n k) → ℝ) → ℝ)
    (A : ∀ k : Fin s, Matrix (Fin m) (Fin (n k)) ℝ)
    (a : Fin m → ℝ) :
    (∀ (uStar : Fin m → ℝ) (x : BlockVector s n),
      lagrangian n f0 A a uStar x =
        -dotProduct a uStar +
          ∑ k : Fin s,
            (f0 k (x k) + dotProduct (x k) ((A k).transpose.mulVec uStar))) ∧
      (∀ uStar : Fin m → ℝ,
        dualFunction n f0 A a uStar =
          ((-(dotProduct a uStar) : ℝ) : EReal) -
            ∑ k : Fin s,
              ERealConvex.fenchelConjugate (fun xk : Fin (n k) → ℝ => (f0 k xk : EReal))
                (fun j : Fin (n k) => -((A k).transpose.mulVec uStar j))) ∧
      ((∀ k : Fin s, ConvexOn ℝ Set.univ (f0 k)) →
        (∀ (u v : Fin m → ℝ) {α β : ℝ},
          0 ≤ α → 0 ≤ β → α + β = 1 →
            dualPenalty n f0 A a (α • u + β • v) ≤
              (α : EReal) * dualPenalty n f0 A a u +
                (β : EReal) * dualPenalty n f0 A a v) ∧
          ((∃ u : Fin m → ℝ, IsKuhnTuckerVector n f0 A a u) →
            ∀ uStar : Fin m → ℝ,
              IsKuhnTuckerVector n f0 A a uStar ↔
                IsDualPenaltyMinimizer n f0 A a uStar)) := by
  refine ⟨lagrangian_eq_shift_add_sum_transpose n f0 A a,
    dualFunction_eq_shift_sub_sum_conjugates n f0 A a, ?_⟩
  intro hconvex
  refine ⟨dualPenalty_jensen n f0 A a hconvex, ?_⟩
  intro h_exists uStar
  exact (isKuhnTuckerVector_iff_dualFunctionMaximizer_of_exists n f0 A a h_exists uStar).trans
    (dualPenaltyMinimizer_iff_dualFunctionMaximizer n f0 A a uStar).symm

end

end SeparableEquality
