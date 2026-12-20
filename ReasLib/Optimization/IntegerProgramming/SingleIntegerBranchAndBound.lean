/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Branching
public import ReasLib.Optimization.IntegerProgramming.EnumerationTree
public import ReasLib.Optimization.FeasibleRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-and-bound with one integer variable

For a mixed-integer linear program with one integer coordinate, the module defines
the node LPs and the rules for branching and fathoming by an LP lower bound. If the
root LP has a unique minimizer with a fractional integer coordinate, any child LP
minimizer has that coordinate at the corresponding floor or ceiling. A valid
enumeration tree rooted at the unrestricted node then has at most three nodes
whenever the root LP has a unique minimizer.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.5.
-/

open scoped Matrix

@[expose] public section

/-- A mixed integer linear program with one distinguished integer variable and `n` continuous
variables. Its LP relaxation is the mixed polyhedron
`{(x, y) | A x + G y ≤ b} ⊆ ℝ × ℝ^n`, and its mixed-integer feasible set is obtained by requiring
the unique integer coordinate `x` to lie in `ℤ`. -/
structure OneIntegerVariableMILP (m n : ℕ) where
  integerMatrix : Matrix (Fin m) (Fin 1) ℚ
  continuousMatrix : Matrix (Fin m) (Fin n) ℚ
  rhs : Fin m → ℚ
  integerObjective : Fin 1 → ℝ
  continuousObjective : Fin n → ℝ

namespace OneIntegerVariableMILP

variable {m n : ℕ}

/-- The LP relaxation feasible region of `P`. -/
def lpRelaxation (P : OneIntegerVariableMILP m n) : Set (MixedRealPoint 1 n) :=
  rational_mixed_polyhedron P.integerMatrix P.continuousMatrix P.rhs

/-- The mixed-integer feasible region of `P`, obtained by requiring the unique distinguished
integer coordinate to be integral. -/
def mipFeasibleSet (P : OneIntegerVariableMILP m n) : Set (MixedRealPoint 1 n) :=
  mixed_integer_points P.lpRelaxation

/-- The linear objective value of `P` at `(x, y)`. -/
def objectiveValue (P : OneIntegerVariableMILP m n) (xy : MixedRealPoint 1 n) : ℝ :=
  mixed_linear_objective P.integerObjective P.continuousObjective xy

/-- The unique distinguished coordinate of a point in `ℝ × ℝ^n`. -/
def integerValue (xy : MixedRealPoint 1 n) : ℝ :=
  xy.1 0

/-- LP feasibility is the rowwise constraint system after casting the rational data to `ℝ`. -/
@[simp] theorem mem_lpRelaxation_iff (P : OneIntegerVariableMILP m n) (xy : MixedRealPoint 1 n) :
    xy ∈ P.lpRelaxation ↔
      (P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ xy.1 +
          (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ xy.2 ≤
        fun i ↦ (P.rhs i : ℝ) :=
  mem_rational_mixed_polyhedron_iff

/-- The objective value is the sum of the dot products for the two coordinate blocks. -/
@[simp] theorem objectiveValue_def (P : OneIntegerVariableMILP m n) (xy : MixedRealPoint 1 n) :
    P.objectiveValue xy =
      P.integerObjective ⬝ᵥ xy.1 + P.continuousObjective ⬝ᵥ xy.2 :=
  mixed_linear_objective_def _ _ _

/-- The distinguished coordinate of a pair is coordinate zero of its first block. -/
@[simp] theorem integerValue_mk (x : Fin 1 → ℝ) (y : Fin n → ℝ) :
    integerValue (x, y) = x 0 :=
  rfl

/-- Membership in the MIP feasible set is LP feasibility together with integrality of the unique
distinguished coordinate. -/
theorem mem_mipFeasibleSet_iff (P : OneIntegerVariableMILP m n) (xy : MixedRealPoint 1 n) :
    xy ∈ P.mipFeasibleSet ↔ xy ∈ P.lpRelaxation ∧ ∃ z : ℤ, integerValue xy = (z : ℝ) := by
  constructor
  · intro hxy
    rcases (mem_mixed_integer_points_iff.mp hxy) with ⟨hlp, hint⟩
    rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff] at hint
    rcases hint with ⟨z, hz⟩
    refine ⟨hlp, z 0, ?_⟩
    simpa [integerValue] using congrFun hz 0
  · rintro ⟨hlp, z, hz⟩
    refine (mem_mixed_integer_points_iff).2 ⟨hlp, ?_⟩
    rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff]
    refine ⟨fun _ ↦ z, ?_⟩
    funext j
    fin_cases j
    simpa [integerValue] using hz

/-- The LP relaxation of `P` restricted to the branch-and-bound node `N`. -/
def NodeLpFeasible (P : OneIntegerVariableMILP m n)
    (N : SingleIntegerBranchNode) (xy : MixedRealPoint 1 n) : Prop :=
  xy ∈ P.lpRelaxation ∧ N.Allows (integerValue xy)

/-- `xy` is an optimal solution of the node LP relaxation for the minimization problem `P`. -/
def IsNodeLpOptimalSolution (P : OneIntegerVariableMILP m n)
    (N : SingleIntegerBranchNode) (xy : MixedRealPoint 1 n) : Prop :=
  P.NodeLpFeasible N xy ∧
    ∀ xy', P.NodeLpFeasible N xy' → P.objectiveValue xy ≤ P.objectiveValue xy'

/-- The LP relaxation of `P` has a unique optimal solution at the root node. -/
def RootHasUniqueLpOptimalSolution (P : OneIntegerVariableMILP m n) : Prop :=
  ∃! xy : MixedRealPoint 1 n, P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root xy

/-- The node `N` is fathomed by LP-relaxation lower bounds when an incumbent mixed-integer
solution has objective value no greater than the optimal value of the node LP relaxation. -/
def FathomedByLpLowerBound (P : OneIntegerVariableMILP m n) (N : SingleIntegerBranchNode) : Prop :=
  ∃ incumbent xy,
    incumbent ∈ P.mipFeasibleSet ∧
      P.IsNodeLpOptimalSolution N xy ∧
      P.objectiveValue incumbent ≤ P.objectiveValue xy

/-- An incumbent mixed-integer feasible point whose value is no greater than the optimal node LP
value certifies fathoming by LP-relaxation lower bounds. -/
theorem fathomedByLpLowerBound_of_le
    (P : OneIntegerVariableMILP m n)
    (N : SingleIntegerBranchNode)
    {incumbent xy : MixedRealPoint 1 n}
    (hincumbent : incumbent ∈ P.mipFeasibleSet)
    (hopt : P.IsNodeLpOptimalSolution N xy)
    (hle : P.objectiveValue incumbent ≤ P.objectiveValue xy) :
    P.FathomedByLpLowerBound N :=
  ⟨incumbent, xy, hincumbent, hopt, hle⟩

end OneIntegerVariableMILP

/-- `IsVariableBranchingWithLpLowerBoundsTree P T` means that `T` is an enumeration tree produced
by branch-and-bound on a mixed integer linear program with one integer variable, where every
branched node uses variable branching on the unique integer coordinate at a fractional optimal LP
solution and every leaf is fathomed by infeasibility, by an integral optimal LP solution, or by
comparing the node LP lower bound with an incumbent mixed-integer feasible solution. -/
inductive IsVariableBranchingWithLpLowerBoundsTree
    {m n : ℕ} (P : OneIntegerVariableMILP m n) :
    EnumerationTree SingleIntegerBranchNode → Prop
  /-- An infeasible LP relaxation gives a leaf. -/
  | leaf_infeasible {N : SingleIntegerBranchNode}
      (hinfeasible : ∀ xy, ¬ P.NodeLpFeasible N xy) :
      IsVariableBranchingWithLpLowerBoundsTree P (.leaf N)
  /-- An integral optimal LP solution gives a leaf. -/
  | leaf_integral {N : SingleIntegerBranchNode} {xy : MixedRealPoint 1 n}
      (hopt : P.IsNodeLpOptimalSolution N xy)
      (hintegral : Int.fract (OneIntegerVariableMILP.integerValue xy) = 0) :
      IsVariableBranchingWithLpLowerBoundsTree P (.leaf N)
  /-- An incumbent mixed-integer feasible value no greater than the node LP optimum also gives a
  leaf. -/
  | leaf_bounded {N : SingleIntegerBranchNode}
      (hbounded : P.FathomedByLpLowerBound N) :
      IsVariableBranchingWithLpLowerBoundsTree P (.leaf N)
  /-- A fractional optimal LP solution is branched by the standard left/right variable split. -/
  | branch {N : SingleIntegerBranchNode}
      {left right : EnumerationTree SingleIntegerBranchNode} {xy : MixedRealPoint 1 n}
      (hopt : P.IsNodeLpOptimalSolution N xy)
      (hfractional : Int.fract (OneIntegerVariableMILP.integerValue xy) ≠ 0)
      (hleft_root :
        left.rootLabel = N.leftChild (OneIntegerVariableMILP.integerValue xy))
      (hright_root :
        right.rootLabel = N.rightChild (OneIntegerVariableMILP.integerValue xy))
      (hleft :
        IsVariableBranchingWithLpLowerBoundsTree P left)
      (hright :
        IsVariableBranchingWithLpLowerBoundsTree P right) :
      IsVariableBranchingWithLpLowerBoundsTree P (.branch N left right)

namespace OneIntegerVariableMILP

/-- The root LP relaxation is convex because each row inequality is
preserved under convex combinations. -/
lemma lpRelaxation_convex (P : OneIntegerVariableMILP m n) :
    Convex ℝ P.lpRelaxation := by
  intro x hx y hy a s ha hs has
  rw [P.mem_lpRelaxation_iff] at hx hy ⊢
  intro i
  -- Combine the two row inequalities with the same convex weights.
  have hax :
      a *
          (((P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ x.1 +
              (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ x.2) i) ≤
        a * (P.rhs i : ℝ) :=
    mul_le_mul_of_nonneg_left (hx i) ha
  have hsy :
      s *
          (((P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ y.1 +
              (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ y.2) i) ≤
        s * (P.rhs i : ℝ) :=
    mul_le_mul_of_nonneg_left (hy i) hs
  have hsum := add_le_add hax hsy
  calc
    (((P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ (a • x.1 + s • y.1) +
          (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ (a • x.2 + s • y.2)) i)
        = a *
              (((P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ x.1 +
                  (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ x.2) i) +
            s *
              (((P.integerMatrix.map (Rat.castHom ℝ)) *ᵥ y.1 +
                  (P.continuousMatrix.map (Rat.castHom ℝ)) *ᵥ y.2) i) := by
            simp [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              left_distrib, add_assoc,
              add_left_comm, add_comm]
    _ ≤ a * (P.rhs i : ℝ) + s * (P.rhs i : ℝ) := hsum
    _ = (P.rhs i : ℝ) := by
      calc
        a * (P.rhs i : ℝ) + s * (P.rhs i : ℝ) = (a + s) * (P.rhs i : ℝ) := by ring
        _ = (P.rhs i : ℝ) := by rw [has, one_mul]

/-- The linear objective evaluates an affine combination with weights `1 - t` and `t`
as the same combination of the objective values, for every real `t`. -/
lemma objectiveValue_convexCombination
    (P : OneIntegerVariableMILP m n)
    (x y : MixedRealPoint 1 n)
    (t : ℝ) :
    P.objectiveValue ((1 - t) • x + t • y) =
      (1 - t) * P.objectiveValue x + t * P.objectiveValue y := by
  -- Expand the objective on each block and collect the weighted terms.
  simp [OneIntegerVariableMILP.objectiveValue_def, dotProduct_add, dotProduct_smul, smul_eq_mul,
    left_distrib, add_assoc, add_left_comm, add_comm]

/-- The unique root LP minimizer has strictly smaller objective value than
every distinct root-feasible point. -/
lemma rootOptimalObjective_lt_of_ne
    (P : OneIntegerVariableMILP m n)
    {xRoot y : MixedRealPoint 1 n}
    (hxRoot : P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root xRoot)
    (huniq : ∀ y', P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root y' → y' = xRoot)
    (hy : P.NodeLpFeasible SingleIntegerBranchNode.root y)
    (hne : y ≠ xRoot) :
    P.objectiveValue xRoot < P.objectiveValue y := by
  have hroot_le : P.objectiveValue xRoot ≤ P.objectiveValue y := hxRoot.2 y hy
  by_contra hnotlt
  have hy_le : P.objectiveValue y ≤ P.objectiveValue xRoot := le_of_not_gt hnotlt
  have hEq : P.objectiveValue y = P.objectiveValue xRoot := le_antisymm hy_le hroot_le
  -- Equality of objective values upgrades `y` to another root optimum, contradicting uniqueness.
  have hy_opt : P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root y := by
    refine ⟨hy, ?_⟩
    intro y' hy'
    calc
      P.objectiveValue y = P.objectiveValue xRoot := hEq
      _ ≤ P.objectiveValue y' := hxRoot.2 y' hy'
  exact hne (huniq y hy_opt)

/-- If the unique root LP minimizer `xRoot` has a fractional distinguished coordinate, every
optimizer of the left child has distinguished coordinate `⌊integerValue xRoot⌋`. -/
lemma integerValue_eq_floor_of_leftChildOptimal
    (P : OneIntegerVariableMILP m n)
    {xRoot y : MixedRealPoint 1 n}
    (hxRoot : P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root xRoot)
    (huniq : ∀ y', P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root y' → y' = xRoot)
    (hfractional : Int.fract (OneIntegerVariableMILP.integerValue xRoot) ≠ 0)
    (hy :
      P.IsNodeLpOptimalSolution
        (SingleIntegerBranchNode.root.leftChild (OneIntegerVariableMILP.integerValue xRoot)) y) :
    OneIntegerVariableMILP.integerValue y =
      Int.floor (OneIntegerVariableMILP.integerValue xRoot) := by
  have hy_lp : y ∈ P.lpRelaxation := hy.1.1
  have hy_bound :
      OneIntegerVariableMILP.integerValue y ≤
        Int.floor (OneIntegerVariableMILP.integerValue xRoot) := by
    exact (SingleIntegerBranchNode.allows_leftChild_iff _ _ _).1 hy.1.2 |>.2
  have hfloor_lt_root :
      (Int.floor (OneIntegerVariableMILP.integerValue xRoot) : ℝ) <
        OneIntegerVariableMILP.integerValue xRoot := by
    exact Int.floor_lt_self_iff.2 (Int.fract_ne_zero_iff.1 hfractional)
  have hy_root : P.NodeLpFeasible SingleIntegerBranchNode.root y := ⟨hy_lp, by simp⟩
  have hy_ne_root : y ≠ xRoot := by
    intro hEq
    subst hEq
    linarith
  by_cases hboundary :
      OneIntegerVariableMILP.integerValue y =
        Int.floor (OneIntegerVariableMILP.integerValue xRoot)
  · exact hboundary
  · have hy_lt :
        OneIntegerVariableMILP.integerValue y <
          Int.floor (OneIntegerVariableMILP.integerValue xRoot) :=
      lt_of_le_of_ne hy_bound hboundary
    let t : ℝ :=
      (OneIntegerVariableMILP.integerValue xRoot -
          Int.floor (OneIntegerVariableMILP.integerValue xRoot)) /
        (OneIntegerVariableMILP.integerValue xRoot -
          OneIntegerVariableMILP.integerValue y)
    let u : MixedRealPoint 1 n := (1 - t) • xRoot + t • y
    have hden_pos :
        0 <
          OneIntegerVariableMILP.integerValue xRoot -
            OneIntegerVariableMILP.integerValue y := by
      linarith
    have hnum_pos :
        0 <
          OneIntegerVariableMILP.integerValue xRoot -
            Int.floor (OneIntegerVariableMILP.integerValue xRoot) := by
      linarith
    have ht_pos : 0 < t := by
      exact div_pos hnum_pos hden_pos
    have ht_lt_one : t < 1 := by
      have hnum_lt_den :
          OneIntegerVariableMILP.integerValue xRoot -
              Int.floor (OneIntegerVariableMILP.integerValue xRoot) <
            OneIntegerVariableMILP.integerValue xRoot -
              OneIntegerVariableMILP.integerValue y := by
        linarith
      dsimp [t]
      exact (div_lt_one hden_pos).2 hnum_lt_den
    have h_one_sub_nonneg : 0 ≤ 1 - t := by
      linarith
    have hu_lp : u ∈ P.lpRelaxation := by
      -- The interpolated point stays in the root LP relaxation by convexity.
      exact P.lpRelaxation_convex hxRoot.1.1 hy_lp h_one_sub_nonneg ht_pos.le (by ring)
    have hden_ne :
        OneIntegerVariableMILP.integerValue xRoot -
            OneIntegerVariableMILP.integerValue y ≠ 0 := by
      linarith
    have hu_scalar :
        (1 - t) * OneIntegerVariableMILP.integerValue xRoot +
            t * OneIntegerVariableMILP.integerValue y =
          Int.floor (OneIntegerVariableMILP.integerValue xRoot) := by
      dsimp [t]
      field_simp [hden_ne]
      rw [Int.fract]
      ring_nf
    have hu_boundary :
        OneIntegerVariableMILP.integerValue u =
          Int.floor (OneIntegerVariableMILP.integerValue xRoot) := by
      -- The interpolation parameter was chosen so the distinguished coordinate lands on the floor.
      calc
        OneIntegerVariableMILP.integerValue u =
            (1 - t) * OneIntegerVariableMILP.integerValue xRoot +
              t * OneIntegerVariableMILP.integerValue y := by
                simp [u, OneIntegerVariableMILP.integerValue, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul]
        _ = Int.floor (OneIntegerVariableMILP.integerValue xRoot) := hu_scalar
    have hu_child :
        P.NodeLpFeasible
          (SingleIntegerBranchNode.root.leftChild (OneIntegerVariableMILP.integerValue xRoot)) u := by
      refine ⟨hu_lp, ?_⟩
      rw [SingleIntegerBranchNode.allows_leftChild_iff]
      constructor
      · simp
      · simp [hu_boundary]
    have hroot_obj_lt :
        P.objectiveValue xRoot < P.objectiveValue y :=
      P.rootOptimalObjective_lt_of_ne hxRoot huniq hy_root hy_ne_root
    have hu_obj_lt : P.objectiveValue u < P.objectiveValue y := by
      have h_one_sub_pos : 0 < 1 - t := by
        linarith
      have hx_scaled :
          (1 - t) * P.objectiveValue xRoot < (1 - t) * P.objectiveValue y :=
        mul_lt_mul_of_pos_left hroot_obj_lt h_one_sub_pos
      calc
        P.objectiveValue u =
            (1 - t) * P.objectiveValue xRoot + t * P.objectiveValue y := by
              rw [P.objectiveValue_convexCombination]
        _ < (1 - t) * P.objectiveValue y + t * P.objectiveValue y := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_lt_add_right hx_scaled (t * P.objectiveValue y)
        _ = P.objectiveValue y := by ring
    have hy_u : P.objectiveValue y ≤ P.objectiveValue u := hy.2 u hu_child
    linarith

/-- If the unique root LP minimizer `xRoot` has a fractional distinguished coordinate, every
optimizer of the right child has distinguished coordinate `⌈integerValue xRoot⌉`. -/
lemma integerValue_eq_ceil_of_rightChildOptimal
    (P : OneIntegerVariableMILP m n)
    {xRoot y : MixedRealPoint 1 n}
    (hxRoot : P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root xRoot)
    (huniq : ∀ y', P.IsNodeLpOptimalSolution SingleIntegerBranchNode.root y' → y' = xRoot)
    (hfractional : Int.fract (OneIntegerVariableMILP.integerValue xRoot) ≠ 0)
    (hy :
      P.IsNodeLpOptimalSolution
        (SingleIntegerBranchNode.root.rightChild (OneIntegerVariableMILP.integerValue xRoot)) y) :
    OneIntegerVariableMILP.integerValue y =
      Int.ceil (OneIntegerVariableMILP.integerValue xRoot) := by
  have hy_lp : y ∈ P.lpRelaxation := hy.1.1
  have hy_bound :
      (Int.ceil (OneIntegerVariableMILP.integerValue xRoot) : ℝ) ≤
        OneIntegerVariableMILP.integerValue y := by
    exact (SingleIntegerBranchNode.allows_rightChild_iff _ _ _).1 hy.1.2 |>.2
  have hroot_not_int : OneIntegerVariableMILP.integerValue xRoot ∉ Set.range Int.cast :=
    Int.fract_ne_zero_iff.1 hfractional
  have hceil_eq_int :
      Int.ceil (OneIntegerVariableMILP.integerValue xRoot) =
        Int.floor (OneIntegerVariableMILP.integerValue xRoot) + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).2 hroot_not_int
  have hroot_lt_ceil :
      OneIntegerVariableMILP.integerValue xRoot <
        Int.ceil (OneIntegerVariableMILP.integerValue xRoot) := by
    rw [hceil_eq_int, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have hy_root : P.NodeLpFeasible SingleIntegerBranchNode.root y := ⟨hy_lp, by simp⟩
  have hy_ne_root : y ≠ xRoot := by
    intro hEq
    subst hEq
    linarith
  by_cases hboundary :
      OneIntegerVariableMILP.integerValue y =
        Int.ceil (OneIntegerVariableMILP.integerValue xRoot)
  · exact hboundary
  · have hy_gt :
        (Int.ceil (OneIntegerVariableMILP.integerValue xRoot) : ℝ) <
          OneIntegerVariableMILP.integerValue y :=
      lt_of_le_of_ne hy_bound (by simpa [eq_comm] using hboundary)
    let t : ℝ :=
      (Int.ceil (OneIntegerVariableMILP.integerValue xRoot) -
          OneIntegerVariableMILP.integerValue xRoot) /
        (OneIntegerVariableMILP.integerValue y -
          OneIntegerVariableMILP.integerValue xRoot)
    let u : MixedRealPoint 1 n := (1 - t) • xRoot + t • y
    have hden_pos :
        0 <
          OneIntegerVariableMILP.integerValue y -
            OneIntegerVariableMILP.integerValue xRoot := by
      linarith
    have hnum_pos :
        0 <
          Int.ceil (OneIntegerVariableMILP.integerValue xRoot) -
            OneIntegerVariableMILP.integerValue xRoot := by
      linarith
    have ht_pos : 0 < t := by
      exact div_pos hnum_pos hden_pos
    have ht_lt_one : t < 1 := by
      have hnum_lt_den :
          Int.ceil (OneIntegerVariableMILP.integerValue xRoot) -
              OneIntegerVariableMILP.integerValue xRoot <
            OneIntegerVariableMILP.integerValue y -
              OneIntegerVariableMILP.integerValue xRoot := by
        linarith
      dsimp [t]
      exact (div_lt_one hden_pos).2 hnum_lt_den
    have h_one_sub_nonneg : 0 ≤ 1 - t := by
      linarith
    have hu_lp : u ∈ P.lpRelaxation := by
      -- The same convexity argument keeps the interpolation inside the root relaxation.
      exact P.lpRelaxation_convex hxRoot.1.1 hy_lp h_one_sub_nonneg ht_pos.le (by ring)
    have hden_ne :
        OneIntegerVariableMILP.integerValue y -
            OneIntegerVariableMILP.integerValue xRoot ≠ 0 := by
      linarith
    have hu_scalar :
        (1 - t) * OneIntegerVariableMILP.integerValue xRoot +
            t * OneIntegerVariableMILP.integerValue y =
          Int.ceil (OneIntegerVariableMILP.integerValue xRoot) := by
      have hceil_eq_real :
          ((Int.ceil (OneIntegerVariableMILP.integerValue xRoot) : ℤ) : ℝ) =
            Int.floor (OneIntegerVariableMILP.integerValue xRoot) + 1 := by
        exact_mod_cast hceil_eq_int
      dsimp [t]
      field_simp [hden_ne]
      rw [hceil_eq_real]
      simp
      ring_nf
    have hu_boundary :
        OneIntegerVariableMILP.integerValue u =
          Int.ceil (OneIntegerVariableMILP.integerValue xRoot) := by
      -- The chosen interpolation parameter now lands on the ceiling boundary.
      calc
        OneIntegerVariableMILP.integerValue u =
            (1 - t) * OneIntegerVariableMILP.integerValue xRoot +
              t * OneIntegerVariableMILP.integerValue y := by
                simp [u, OneIntegerVariableMILP.integerValue, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul]
        _ = Int.ceil (OneIntegerVariableMILP.integerValue xRoot) := hu_scalar
    have hu_child :
        P.NodeLpFeasible
          (SingleIntegerBranchNode.root.rightChild (OneIntegerVariableMILP.integerValue xRoot)) u := by
      refine ⟨hu_lp, ?_⟩
      rw [SingleIntegerBranchNode.allows_rightChild_iff]
      constructor
      · simp
      · simp [hu_boundary]
    have hroot_obj_lt :
        P.objectiveValue xRoot < P.objectiveValue y :=
      P.rootOptimalObjective_lt_of_ne hxRoot huniq hy_root hy_ne_root
    have hu_obj_lt : P.objectiveValue u < P.objectiveValue y := by
      have h_one_sub_pos : 0 < 1 - t := by
        linarith
      have hx_scaled :
          (1 - t) * P.objectiveValue xRoot < (1 - t) * P.objectiveValue y :=
        mul_lt_mul_of_pos_left hroot_obj_lt h_one_sub_pos
      calc
        P.objectiveValue u =
            (1 - t) * P.objectiveValue xRoot + t * P.objectiveValue y := by
              rw [P.objectiveValue_convexCombination]
        _ < (1 - t) * P.objectiveValue y + t * P.objectiveValue y := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_lt_add_right hx_scaled (t * P.objectiveValue y)
        _ = P.objectiveValue y := by ring
    have hy_u : P.objectiveValue y ≤ P.objectiveValue u := hy.2 u hu_child
    linarith

/-- A valid variable-branching enumeration tree rooted at the unrestricted node has at most three
nodes if the root LP relaxation has a unique minimizer. -/
theorem enumerationTree_size_le_three
    {m n : ℕ}
    (P : OneIntegerVariableMILP m n)
    (T : EnumerationTree SingleIntegerBranchNode)
    (hroot : P.RootHasUniqueLpOptimalSolution)
    (htree : IsVariableBranchingWithLpLowerBoundsTree P T)
    (hroot_label : T.rootLabel = SingleIntegerBranchNode.root) :
    T.size ≤ 3 := by
  obtain ⟨xRoot, hxRoot, huniq⟩ := hroot
  cases htree with
  | leaf_infeasible hinfeasible =>
      simp
  | leaf_integral hopt hintegral =>
      simp
  | leaf_bounded hbounded =>
      simp
  | @branch N left right xy hopt hfractional hleft_root hright_root hleft hright =>
      have hnode : N = SingleIntegerBranchNode.root := by
        simpa using hroot_label
      subst hnode
      -- Uniqueness identifies the branch witness with the unique root LP optimum.
      have hxy : xy = xRoot := huniq xy hopt
      subst xy
      have hleft_size : left.size = 1 := by
        cases hleft with
        | leaf_infeasible hinfeasible =>
            simp
        | leaf_integral hoptLeft hintegral =>
            simp
        | leaf_bounded hbounded =>
            simp
        | @branch Nleft leftleft leftright xyLeft hoptLeft hfractionalLeft
            hleftleft_root hleftright_root hleftleft hleftright =>
            have hleft_node :
                Nleft = SingleIntegerBranchNode.root.leftChild
                  (OneIntegerVariableMILP.integerValue xRoot) := by
              simpa using hleft_root
            subst hleft_node
            -- A second left branch would force the child optimum onto the
            -- integer boundary, contradicting the child's fractional branching witness.
            have hboundary :=
              P.integerValue_eq_floor_of_leftChildOptimal hxRoot huniq hfractional hoptLeft
            have hfrac_zero :
                Int.fract (OneIntegerVariableMILP.integerValue xyLeft) = 0 := by
              simp [hboundary]
            exact False.elim (hfractionalLeft hfrac_zero)
      have hright_size : right.size = 1 := by
        cases hright with
        | leaf_infeasible hinfeasible =>
            simp
        | leaf_integral hoptRight hintegral =>
            simp
        | leaf_bounded hbounded =>
            simp
        | @branch Nright rightleft rightright xyRight hoptRight hfractionalRight
            hrightleft_root hrightright_root hrightleft hrightright =>
            have hright_node :
                Nright = SingleIntegerBranchNode.root.rightChild
                  (OneIntegerVariableMILP.integerValue xRoot) := by
              simpa using hright_root
            subst hright_node
            -- The same boundary argument rules out branching on the right child as well.
            have hboundary :=
              P.integerValue_eq_ceil_of_rightChildOptimal hxRoot huniq hfractional hoptRight
            have hfrac_zero :
                Int.fract (OneIntegerVariableMILP.integerValue xyRight) = 0 := by
              simp [hboundary]
            exact False.elim (hfractionalRight hfrac_zero)
      -- Once both children are leaves, the whole enumeration tree has exactly three nodes.
      simp [EnumerationTree.size_branch, hleft_size, hright_size]

end OneIntegerVariableMILP

end
