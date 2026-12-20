/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Symmetry in binary enumeration trees

An enumeration node records which variables are fixed to zero or one and
which binary assignments are feasible. A subgroup of variable permutations
defines when nodes and solutions are isomorphic. An isomorphic node earlier
in the enumeration order suffices for pruning because it represents every
solution at the current node up to relabelling. The module also states the
solution-level witness required by an orbital-fixing rule.
-/

open Set

@[expose] public section

universe u

variable {α : Type u}

/-- A node of a `0/1` enumeration tree, recorded by the variables fixed to `0`, the variables
fixed to `1`, and the binary solutions feasible at that node. -/
structure EnumerationNode (α : Type u) where
  fixedZero : Set α
  fixedOne : Set α
  solutions : Set (α → Bool)

/-- Relabel a binary solution by the permutation `π` of the variable indices. -/
def permute_binary_solution (π : Equiv.Perm α) (x : α → Bool) : α → Bool :=
  x ∘ π.symm

/-- `permute_binary_solution` acts by precomposition with `π.symm`. -/
theorem permute_binary_solution_apply
    (π : Equiv.Perm α) (x : α → Bool) (a : α) :
    permute_binary_solution π x a = x (π.symm a) := rfl

/-- `permute_binary_solution π` is the canonical domain action of the inverse permutation `π⁻¹`
on binary solutions. -/
theorem permute_binary_solution_eq_domMulAct_smul
    (π : Equiv.Perm α) (x : α → Bool) :
    permute_binary_solution π x = DomMulAct.mk π⁻¹ • x := by
  rfl

/-- The feasible solutions of `node` after relabelling their coordinates by `π`. -/
def permuted_node_solutions (π : Equiv.Perm α) (node : EnumerationNode α) : Set (α → Bool) :=
  permute_binary_solution π '' node.solutions

/-- Membership in `permuted_node_solutions π node` means that the solution comes from a feasible
solution of `node` by applying the relabelling `π`. -/
theorem mem_permuted_node_solutions_iff
    (π : Equiv.Perm α) (node : EnumerationNode α) (x : α → Bool) :
    x ∈ permuted_node_solutions π node ↔
      ∃ y ∈ node.solutions, permute_binary_solution π y = x := Iff.rfl

namespace EnumerationNode

/-- Relabel all data of an enumeration node by the permutation `π`. -/
def permute (node : EnumerationNode α) (π : Equiv.Perm α) : EnumerationNode α where
  fixedZero := π '' node.fixedZero
  fixedOne := π '' node.fixedOne
  solutions := permuted_node_solutions π node

/-- The fixed-zero set of a relabelled node is the image of the original set. -/
@[simp] theorem permute_fixedZero (node : EnumerationNode α) (π : Equiv.Perm α) :
    (node.permute π).fixedZero = π '' node.fixedZero := rfl

/-- The fixed-one set of a relabelled node is the image of the original set. -/
@[simp] theorem permute_fixedOne (node : EnumerationNode α) (π : Equiv.Perm α) :
    (node.permute π).fixedOne = π '' node.fixedOne := rfl

/-- The solution set of a relabelled node is the relabelled solution set. -/
@[simp] theorem permute_solutions (node : EnumerationNode α) (π : Equiv.Perm α) :
    (node.permute π).solutions = permuted_node_solutions π node := rfl

/-- Membership in the solution set of `node.permute π` means that the solution comes from a
solution of `node` by relabelling its coordinates via `π`. -/
theorem mem_permute_solutions_iff
    (node : EnumerationNode α) (π : Equiv.Perm α) (x : α → Bool) :
    x ∈ (node.permute π).solutions ↔
      ∃ y ∈ node.solutions, permute_binary_solution π y = x :=
  mem_permuted_node_solutions_iff π node x

end EnumerationNode

/-- Two binary solutions are isomorphic if one is obtained from the other by a permutation from
the symmetry group `Γ`. -/
def solutions_are_isomorphic
    (Γ : Subgroup (Equiv.Perm α)) (x y : α → Bool) : Prop :=
  ∃ π ∈ Γ, permute_binary_solution π x = y

/-- Unfolding `solutions_are_isomorphic` gives a symmetry from `Γ` mapping `x` to `y`. -/
theorem solutions_are_isomorphic_iff
    (Γ : Subgroup (Equiv.Perm α)) (x y : α → Bool) :
    solutions_are_isomorphic Γ x y ↔ ∃ π ∈ Γ, permute_binary_solution π x = y := Iff.rfl

/-- `solutions_are_isomorphic` is the orbit relation for the canonical domain action of
permutations on binary solutions, expressed using the original subgroup `Γ`. -/
theorem solutions_are_isomorphic_iff_exists_domMulAct_smul
    (Γ : Subgroup (Equiv.Perm α)) (x y : α → Bool) :
    solutions_are_isomorphic Γ x y ↔ ∃ π ∈ Γ, DomMulAct.mk π • x = y := by
  constructor
  · rintro ⟨π, hπ, hxy⟩
    refine ⟨π⁻¹, Γ.inv_mem hπ, ?_⟩
    simpa [permute_binary_solution_eq_domMulAct_smul] using hxy
  · rintro ⟨π, hπ, hxy⟩
    refine ⟨π⁻¹, Γ.inv_mem hπ, ?_⟩
    simpa [permute_binary_solution_eq_domMulAct_smul] using hxy

/-- Solution isomorphism is symmetric because `Γ` is a subgroup. -/
theorem solutions_are_isomorphic_symm
    {Γ : Subgroup (Equiv.Perm α)} {x y : α → Bool}
    (hxy : solutions_are_isomorphic Γ x y) :
    solutions_are_isomorphic Γ y x := by
  rcases hxy with ⟨π, hπ, hπxy⟩
  refine ⟨π⁻¹, Γ.inv_mem hπ, ?_⟩
  funext a
  have h := congrFun hπxy (π a)
  have h' : x a = y (π a) := by
    simpa [permute_binary_solution] using h
  exact h'.symm

/-- Two enumeration nodes are isomorphic when some permutation in `Γ` carries the fixed-to-`0`
set, the fixed-to-`1` set, and the feasible solution set of the second node onto those of the
first node. -/
def nodes_are_isomorphic
    (Γ : Subgroup (Equiv.Perm α)) (node₁ node₂ : EnumerationNode α) : Prop :=
  ∃ π ∈ Γ, node₂.permute π = node₁

/-- Unfolding `nodes_are_isomorphic` gives the relabelling data witnessing the node isomorphism. -/
theorem nodes_are_isomorphic_iff
    (Γ : Subgroup (Equiv.Perm α)) (node₁ node₂ : EnumerationNode α) :
    nodes_are_isomorphic Γ node₁ node₂ ↔
      ∃ π ∈ Γ,
        π '' node₂.fixedZero = node₁.fixedZero ∧
        π '' node₂.fixedOne = node₁.fixedOne ∧
        permuted_node_solutions π node₂ = node₁.solutions := by
  constructor
  · rintro ⟨π, hπ, hperm⟩
    refine ⟨π, hπ, ?_, ?_, ?_⟩
    · simpa using congrArg EnumerationNode.fixedZero hperm
    · simpa using congrArg EnumerationNode.fixedOne hperm
    · simpa using congrArg EnumerationNode.solutions hperm
  · rintro ⟨π, hπ, hzero, hone, hsolutions⟩
    refine ⟨π, hπ, ?_⟩
    cases node₂
    cases node₁
    cases hzero
    cases hone
    cases hsolutions
    rfl

/-- A node has an isomorphic node to its left when some earlier node in the enumeration order is
isomorphic to it via a permutation from `Γ`. -/
def has_isomorphic_node_to_left
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α) : Prop :=
  ∃ nodeLeft, leftOf nodeLeft node ∧ nodes_are_isomorphic Γ node nodeLeft

/-- Unfolding `has_isomorphic_node_to_left` yields an explicit left node together with the
isomorphism witness. -/
theorem has_isomorphic_node_to_left_iff
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α) :
    has_isomorphic_node_to_left Γ leftOf node ↔
      ∃ nodeLeft, leftOf nodeLeft node ∧ nodes_are_isomorphic Γ node nodeLeft := Iff.rfl

/-- The solutions of `node` that are already represented, up to isomorphism, by solutions in
nodes lying to the left of `node`. -/
def left_isomorphic_solution_set
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α) : Set (α → Bool) :=
  {x | ∃ nodeLeft, leftOf nodeLeft node ∧ ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y}

/-- Unfolding `left_isomorphic_solution_set` says that `x` is represented by an isomorphic
solution in some node to the left. -/
theorem mem_left_isomorphic_solution_set_iff
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α)
    (x : α → Bool) :
    x ∈ left_isomorphic_solution_set Γ leftOf node ↔
      ∃ nodeLeft, leftOf nodeLeft node ∧
        ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y := Iff.rfl

/-- A node is pruned by isomorphism when every feasible binary solution at that node is already
represented, up to isomorphism, by a solution in a node to its left. -/
def is_pruned_by_isomorphism
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α) : Prop :=
  node.solutions ⊆ left_isomorphic_solution_set Γ leftOf node

/-- Unfolding `is_pruned_by_isomorphism` yields the pointwise left-node isomorphic-covering
property. -/
theorem is_pruned_by_isomorphism_iff
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α) :
    is_pruned_by_isomorphism Γ leftOf node ↔
      ∀ x, x ∈ node.solutions →
        ∃ nodeLeft, leftOf nodeLeft node ∧
          ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y := by
  constructor
  · intro hpruned x hx
    exact (mem_left_isomorphic_solution_set_iff Γ leftOf node x).1 (hpruned hx)
  · intro hpruned x hx
    exact (mem_left_isomorphic_solution_set_iff Γ leftOf node x).2 (hpruned x hx)

/-- If a node has an isomorphic node to its left in the enumeration tree, then it is pruned by
isomorphism. -/
theorem has_isomorphic_node_to_left_is_pruned_by_isomorphism
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α)
    (hleft : has_isomorphic_node_to_left Γ leftOf node) :
    is_pruned_by_isomorphism Γ leftOf node := by
  intro x hx
  rcases hleft with ⟨nodeLeft, hnodeLeft, π, hπ, hperm⟩
  have hx' : x ∈ (nodeLeft.permute π).solutions := by
    simpa [hperm] using hx
  rcases EnumerationNode.mem_permute_solutions_iff nodeLeft π x |>.1 hx' with ⟨y, hy, hyx⟩
  refine (mem_left_isomorphic_solution_set_iff Γ leftOf node x).2 ?_
  refine ⟨nodeLeft, hnodeLeft, y, hy, ?_⟩
  exact solutions_are_isomorphic_symm ⟨π, hπ, hyx⟩

/-- If a node is pruned by isomorphism, then each of its solutions is isomorphic to a solution in
some node to its left. -/
theorem pruned_by_isomorphism_has_left_isomorphic_solution
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (node : EnumerationNode α)
    (hpruned : is_pruned_by_isomorphism Γ leftOf node) :
    ∀ x, x ∈ node.solutions →
      ∃ nodeLeft, leftOf nodeLeft node ∧
        ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y :=
  (is_pruned_by_isomorphism_iff Γ leftOf node).1 hpruned

/-- A family member meets the variables fixed to zero at a node and contains a coordinate where a
binary solution takes the value one. -/
def hasOrbitMeetingFixedZero
    (orbitFamily : Set (Set α))
    (node : EnumerationNode α)
    (x : α → Bool) : Prop :=
  ∃ O ∈ orbitFamily, (O ∩ node.fixedZero).Nonempty ∧ ∃ i ∈ O, x i = true

/-- An orbital-fixing rule supplies a solution represented by an isomorphic solution in a node to
the left whenever the orbit and fixed-zero conditions hold. -/
def orbitalFixingWitnessesLeftNodeIsomorphicSolution
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (orbitFamily : Set (Set α))
    (node : EnumerationNode α) : Prop :=
  ∀ ⦃x O i⦄, x ∈ node.solutions → O ∈ orbitFamily →
    (O ∩ node.fixedZero).Nonempty → i ∈ O → x i = true →
      ∃ nodeLeft, leftOf nodeLeft node ∧
        ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y

/-- An orbit meeting the fixed-zero variables yields an isomorphic solution in a node to the left. -/
theorem left_node_contains_isomorphic_solution_of_orbit_meeting_fixed_zero
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (orbitFamily : Set (Set α))
    (node : EnumerationNode α)
    (hOrbitalFixing :
      orbitalFixingWitnessesLeftNodeIsomorphicSolution Γ leftOf orbitFamily node)
    (x : α → Bool)
    (hx : x ∈ node.solutions)
    (hOrbit : hasOrbitMeetingFixedZero orbitFamily node x) :
    ∃ nodeLeft, leftOf nodeLeft node ∧
      ∃ y ∈ nodeLeft.solutions, solutions_are_isomorphic Γ x y := by
  rcases hOrbit with ⟨O, hO, hMeet, i, hi, hxi⟩
  exact hOrbitalFixing hx hO hMeet hi hxi

/-- An orbit meeting the fixed-zero variables places the solution in the canonical left-isomorphic
solution set. -/
theorem mem_left_isomorphic_solution_set_of_orbit_meeting_fixed_zero
    (Γ : Subgroup (Equiv.Perm α))
    (leftOf : EnumerationNode α → EnumerationNode α → Prop)
    (orbitFamily : Set (Set α))
    (node : EnumerationNode α)
    (hOrbitalFixing :
      orbitalFixingWitnessesLeftNodeIsomorphicSolution Γ leftOf orbitFamily node)
    (x : α → Bool)
    (hx : x ∈ node.solutions)
    (hOrbit : hasOrbitMeetingFixedZero orbitFamily node x) :
    x ∈ left_isomorphic_solution_set Γ leftOf node := by
  have hLeft := left_node_contains_isomorphic_solution_of_orbit_meeting_fixed_zero
    Γ leftOf orbitFamily node hOrbitalFixing x hx hOrbit
  exact (mem_left_isomorphic_solution_set_iff Γ leftOf node x).2 hLeft


/-- A finite binary enumeration tree whose nodes are labeled by branch-and-bound subproblems. -/
inductive EnumerationTree (α : Type u) where
  /-- A fathomed subproblem. -/
  | leaf : α → EnumerationTree α
  /-- A branched subproblem with left and right child subtrees. -/
  | branch : α → EnumerationTree α → EnumerationTree α → EnumerationTree α

namespace EnumerationTree

variable {α : Type u}

/-- The label at the root of the enumeration tree. -/
def rootLabel : EnumerationTree α → α
  | leaf a => a
  | branch a _ _ => a

/-- The number of nodes in the enumeration tree. -/
def size : EnumerationTree α → ℕ
  | leaf _ => 1
  | branch _ left right => left.size + right.size + 1

/-- The root label of a leaf is its label. -/
@[simp] theorem rootLabel_leaf (a : α) : rootLabel (.leaf a : EnumerationTree α) = a :=
  rfl

/-- The root label of a branch is the label stored at that branch. -/
@[simp] theorem rootLabel_branch (a : α) (left right : EnumerationTree α) :
    rootLabel (.branch a left right) = a :=
  rfl

/-- A leaf counts as one node. -/
@[simp] theorem size_leaf (a : α) : size (.leaf a : EnumerationTree α) = 1 :=
  rfl

/-- A branch counts as one node in addition to the sizes of its subtrees. -/
@[simp] theorem size_branch (a : α) (left right : EnumerationTree α) :
    size (.branch a left right) = left.size + right.size + 1 :=
  rfl

end EnumerationTree

end
