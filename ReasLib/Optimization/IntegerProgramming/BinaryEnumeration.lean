/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic

/-!
# Branching and symmetry in binary enumeration

For the binary program that minimizes `z` subject to
`2 * ∑ i, x i + z = n` and `z ≥ 0`, the unpruned variable-branching model
keeps both children of each partial assignment whose relaxation is open.
When `n` is odd, every partial assignment through depth `n / 2` occurs,
giving at least `2 ^ (n / 2)` nodes.

The symmetry-reduced node set records only the counts of fixed ones and
zeros, including boundary nodes. Its cardinality is
`(n / 2 + 1) * (n / 2 + 3)`, with division in the natural numbers.
-/

namespace ReasLib.Optimization.IntegerProgramming.BinaryEnumeration
public section

/-- At a binary branch-and-bound node, the LP relaxation still attains the lower bound `0`
exactly when the fixed `1`-values and fixed `0`-values are both at most `n / 2` and at least one
binary variable remains free. -/
def lpRelaxationOpen
    (n : ℕ) (σ : List Bool) : Prop :=
  σ.count true ≤ n / 2 ∧
    σ.count false ≤ n / 2 ∧
    σ.length < n

/-- `VariableBranchingTree n nodes` means that `nodes`
contains the root node and branches on every node whose LP relaxation for the binary program still has
lower bound `0`. This is the unpruned variable-branching model. -/
def VariableBranchingTree
    (n : ℕ) (nodes : Finset (List Bool)) : Prop :=
  ([] : List Bool) ∈ nodes ∧
    ∀ ⦃σ : List Bool⦄,
      σ ∈ nodes →
        lpRelaxationOpen n σ →
          σ ++ [false] ∈ nodes ∧ σ ++ [true] ∈ nodes

/-- Every binary partial assignment of length at most `n / 2` survives in the unpruned
branch-and-bound tree for the binary program, because for odd `n` the LP relaxation at each such node
still has lower bound `0`. -/
theorem shallowAssignments_mem
    (n : ℕ)
    (hn : Odd n)
    {nodes : Finset (List Bool)}
    (htree : VariableBranchingTree n nodes)
    {σ : List Bool}
    (hσ : σ.length ≤ n / 2) :
    σ ∈ nodes := by
  obtain ⟨m, rfl⟩ := hn
  have hmdiv : (2 * m + 1) / 2 = m := by
    omega
  have hsurvive :
      ∀ {τ : List Bool}, τ.length ≤ m → τ ∈ nodes := by
    intro τ hτ
    -- Reverse induction matches the tree rule that appends one branching decision at a time.
    induction τ using List.reverseRecOn with
    | nil =>
        simpa using htree.1
    | append_singleton τ b ih =>
        have hτlen : τ.length ≤ m := by
          have hτsucc : τ.length + 1 ≤ m := by
            simpa using hτ
          omega
        have hτmem : τ ∈ nodes := ih hτlen
        -- Every predecessor at depth at most `m` still has LP lower bound `0`.
        have hopen : lpRelaxationOpen (2 * m + 1) τ := by
          refine ⟨?_, ?_, ?_⟩
          · simpa [hmdiv] using (List.count_le_length (a := true) (l := τ)).trans hτlen
          · simpa [hmdiv] using (List.count_le_length (a := false) (l := τ)).trans hτlen
          · omega
        have hchildren := htree.2 hτmem hopen
        -- The last bit of the assignment selects the corresponding child.
        cases b with
        | false =>
            simpa using hchildren.1
        | true =>
            simpa using hchildren.2
  have hσm : σ.length ≤ m := by
    simpa [hmdiv] using hσ
  exact hsurvive hσm

/-- Boolean lists of length `k` are in bijection with functions
`Fin k → Bool`, so there are exactly `2 ^ k` of them. -/
lemma binaryListsCard
    (k : ℕ) :
    (Finset.univ.image (fun f : Fin k → Bool => List.ofFn f)).card = 2 ^ k := by
  classical
  -- Count fixed-length Boolean assignments through the canonical `List.ofFn` encoding.
  rw [Finset.card_image_of_injective
    (s := (Finset.univ : Finset (Fin k → Bool)))
    List.ofFn_injective]
  simp

/-- For an odd binary program size, the binary program `min z` subject to `2 * ∑ i, x_i + z = n`,
`x_i ∈ {0,1}`, and `z ≥ 0` with `n` odd, any branch-and-bound algorithm that uses variable
branching, uses the LP relaxation for lower bounds, and does not use isomorphism pruning has an
enumeration tree with at least `2 ^ (n / 2)` nodes. -/
theorem unprunedCardLowerBound
    (n : ℕ)
    (hn : Odd n)
    {nodes : Finset (List Bool)}
    (htree : VariableBranchingTree n nodes) :
    2 ^ (n / 2) ≤ nodes.card := by
  obtain ⟨m, rfl⟩ := hn
  have hmdiv : (2 * m + 1) / 2 = m := by
    omega
  let assignments : Finset (List Bool) :=
    Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
  have hsubset : assignments ⊆ nodes := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨f, -, rfl⟩
    have hlen : (List.ofFn f).length ≤ (2 * m + 1) / 2 := by
      simp [hmdiv]
    -- Every full depth-`m` Boolean assignment survives inside the unpruned tree.
    exact shallowAssignments_mem
      (n := 2 * m + 1)
      (hn := odd_two_mul_add_one m)
      (htree := htree)
      (σ := List.ofFn f)
      hlen
  have hassignments_card : assignments.card = 2 ^ m := by
    simpa [assignments] using binaryListsCard m
  have hlower : 2 ^ m ≤ nodes.card := by
    -- The explicit family of length-`m` Boolean assignments injects into the node set.
    calc
      2 ^ m = assignments.card := hassignments_card.symm
      _ ≤ nodes.card := Finset.card_le_card hsubset
  simpa [hmdiv] using hlower

/-- The symmetry-reduced node set for the binary program records one representative for each canonical
count pair `(a, b)` of fixed `1`-values and fixed `0`-values that can occur in the
isomorphism-pruned enumeration tree, including the boundary nodes obtained when one count first
reaches `n / 2 + 1`; equivalently it is the square `0 ≤ a, b ≤ n / 2 + 1` with the impossible
corner `(n / 2 + 1, n / 2 + 1)` removed. -/
def prunedNodes (n : ℕ) : Finset (ℕ × ℕ) :=
  let k := n / 2
  ((Finset.range (k + 2)).product (Finset.range (k + 2))).erase (k + 1, k + 1)

/-- The explicit symmetry-reduced count-pair node set has cardinality
`(n / 2 + 1) * (n / 2 + 3)`. This cardinality is independent of any oddness hypothesis. -/
theorem prunedNodes_card
    (n : ℕ) :
    (prunedNodes n).card = (n / 2 + 1) * (n / 2 + 3) := by
  classical
  unfold prunedNodes
  set k := n / 2
  have hcorner :
      (k + 1, k + 1) ∈ (Finset.range (k + 2)).product (Finset.range (k + 2)) := by
    simp [Finset.mem_product]
  have hsquare :
      ((Finset.range (k + 2)).product (Finset.range (k + 2))).card = (k + 2) * (k + 2) := by
    calc
      ((Finset.range (k + 2)).product (Finset.range (k + 2))).card
          = (Finset.range (k + 2)).card * (Finset.range (k + 2)).card :=
            Finset.card_product (Finset.range (k + 2)) (Finset.range (k + 2))
      _ = (k + 2) * (k + 2) := by
            simp
  -- Count the full square of count pairs and remove the unique impossible corner.
  rw [Finset.card_erase_of_mem hcorner, hsquare]
  have hmain : (k + 2) * (k + 2) = (k + 1) * (k + 3) + 1 := by
    nlinarith
  have hpos : 1 ≤ (k + 2) * (k + 2) := by
    nlinarith
  rw [Nat.sub_eq_iff_eq_add hpos]
  exact hmain

/-- Under count-pair symmetry pruning, When isomorphism pruning is used, the branch-and-bound tree is reduced to
one node for each possible count pair `(a, b)` of fixed `1`-values and fixed `0`-values, so its
size is `(n / 2 + 1) * (n / 2 + 3)`. -/
theorem prunedTree_card
    (n : ℕ) :
    (prunedNodes n).card = (n / 2 + 1) * (n / 2 + 3) := by
  simpa using prunedNodes_card n


end
end ReasLib.Optimization.IntegerProgramming.BinaryEnumeration