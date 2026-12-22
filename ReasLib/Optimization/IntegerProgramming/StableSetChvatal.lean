/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.StableSetCycleBounds
public import ReasLib.Optimization.IntegerProgramming.StableSetPolytope
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Chvátal cuts for stable-set relaxations

A Chvátal certificate combines relaxation rows with nonnegative multipliers
to obtain integral coefficients, then rounds the right-hand side down. The
module constructs an odd-cycle certificate from edge inequalities and an
odd-antihole certificate from clique inequalities. It also constructs a
clique certificate for a web when its length is not divisible by its block size.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

variable {V : Type} (G : SimpleGraph V)

section Chvatal

variable [Fintype V]

open scoped Classical in
/-- A Chvatal inequality for the edge relaxation `Q(G)` is given by nonnegative multipliers on
the edge inequalities together with nonnegative slack on the nonnegativity constraints, producing
an integral coefficient vector and the floored aggregated right-hand side. -/
noncomputable def SimpleGraph.IsEdgeRelaxationChvatalInequality
    (G : SimpleGraph V) (c : V → ℝ) (δ : ℝ) : Prop :=
  ∃ μ : Sym2 V → ℝ, ∃ s : V → ℝ,
    (∀ e : Sym2 V, 0 ≤ μ e) ∧
        (∀ e : Sym2 V, μ e ≠ 0 → e ∈ G.edgeSet) ∧
        (∀ v : V, 0 ≤ s v) ∧
          (∀ v : V, ∃ z : ℤ, c v = (z : ℝ)) ∧
            (fun v ↦ (∑ e : Sym2 V, if v ∈ e then μ e else 0) - s v) = c ∧
              δ = ((Int.floor (∑ e : Sym2 V, μ e) : ℤ) : ℝ)

open scoped Classical in
/-- `SimpleGraph.IsEdgeRelaxationChvatalInequality G c δ` unfolds to the existence of nonnegative edge
multipliers and nonnegative slack coefficients yielding the displayed floored inequality. -/
theorem SimpleGraph.isEdgeRelaxationChvatalInequality_iff
    (G : SimpleGraph V) (c : V → ℝ) (δ : ℝ) :
    SimpleGraph.IsEdgeRelaxationChvatalInequality G c δ ↔
      ∃ μ : Sym2 V → ℝ, ∃ s : V → ℝ,
        (∀ e : Sym2 V, 0 ≤ μ e) ∧
          (∀ e : Sym2 V, μ e ≠ 0 → e ∈ G.edgeSet) ∧
            (∀ v : V, 0 ≤ s v) ∧
              (∀ v : V, ∃ z : ℤ, c v = (z : ℝ)) ∧
                (fun v ↦ (∑ e : Sym2 V, if v ∈ e then μ e else 0) - s v) = c ∧
                  δ = ((Int.floor (∑ e : Sym2 V, μ e) : ℤ) : ℝ) := Iff.rfl

open scoped Classical in
/-- A Chvatal inequality for the clique relaxation `K(G)` is given by nonnegative multipliers on
the clique inequalities together with nonnegative slack on the nonnegativity constraints,
producing an integral coefficient vector and the floored aggregated right-hand side. -/
noncomputable def SimpleGraph.IsCliqueRelaxationChvatalInequality
    (G : SimpleGraph V) (c : V → ℝ) (δ : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, ∃ s : V → ℝ,
    (∀ K : Finset V, 0 ≤ μ K) ∧
      (∀ K : Finset V, μ K ≠ 0 → G.IsClique K) ∧
        (∀ v : V, 0 ≤ s v) ∧
          (∀ v : V, ∃ z : ℤ, c v = (z : ℝ)) ∧
            (fun v ↦ (∑ K : Finset V, μ K * (if v ∈ K then 1 else 0)) - s v) = c ∧
              δ = ((Int.floor (∑ K : Finset V, μ K) : ℤ) : ℝ)

open scoped Classical in
/-- `SimpleGraph.IsCliqueRelaxationChvatalInequality G c δ` unfolds to the existence of nonnegative clique
multipliers and nonnegative slack coefficients yielding the displayed floored inequality. -/
theorem SimpleGraph.isCliqueRelaxationChvatalInequality_iff
    (G : SimpleGraph V) (c : V → ℝ) (δ : ℝ) :
    SimpleGraph.IsCliqueRelaxationChvatalInequality G c δ ↔
      ∃ μ : Finset V → ℝ, ∃ s : V → ℝ,
        (∀ K : Finset V, 0 ≤ μ K) ∧
        (∀ K : Finset V, μ K ≠ 0 → G.IsClique K) ∧
          (∀ v : V, 0 ≤ s v) ∧
            (∀ v : V, ∃ z : ℤ, c v = (z : ℝ)) ∧
                (fun v ↦ (∑ K : Finset V, μ K * (if v ∈ K then 1 else 0)) - s v) = c ∧
                  δ = ((Int.floor (∑ K : Finset V, μ K) : ℤ) : ℝ) := Iff.rfl

end Chvatal

section CyclicCountingHelpers

variable [Fintype V]

/-- The successor index in the cyclic order on `C.length`. -/
private def cycleNextIndex (C : CycleSupport V) (i : Fin C.length) : Fin C.length :=
  finRotate C.length i

/-- The predecessor index in the cyclic order on `C.length`. -/
private def cyclePrevIndex (C : CycleSupport V) (i : Fin C.length) : Fin C.length :=
  (finRotate C.length).symm i

omit [Fintype V] in
/-- The predecessor index maps back to `i` under one cyclic successor
step. -/
private lemma cycleNextIndex_prev (C : CycleSupport V) (i : Fin C.length) :
    cycleNextIndex C (cyclePrevIndex C i) = i := by
  classical
  simpa [cycleNextIndex, cyclePrevIndex] using
    Equiv.apply_symm_apply (finRotate C.length) i

omit [Fintype V] in
/-- Applying the predecessor to the cyclic successor returns the original
index. -/
private lemma cyclePrevIndex_next (C : CycleSupport V) (i : Fin C.length) :
    cyclePrevIndex C (cycleNextIndex C i) = i := by
  classical
  -- The inverse permutation identity gives the successor-then-predecessor cancellation.
  simpa [cycleNextIndex, cyclePrevIndex] using
    Equiv.symm_apply_apply (finRotate C.length) i

omit [Fintype V] in
/-- The predecessor of a cycle index is never the index itself. -/
private lemma cyclePrevIndex_ne (C : CycleSupport V) (i : Fin C.length) :
    cyclePrevIndex C i ≠ i := by
  classical
  -- `finRotate` moves every point when the cycle has length at least `2`, so its inverse cannot
  -- fix `i` either.
  have hmove : finRotate C.length i ≠ i := by
    have hsupport : i ∈ (finRotate C.length).support := by
      simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 3) C.length_ge_three)]
    exact Equiv.Perm.mem_support.mp hsupport
  intro hprev
  have hfixed : finRotate C.length i = i := by
    have hnext := cycleNextIndex_prev C i
    rw [hprev] at hnext
    simpa [cycleNextIndex] using hnext
  exact hmove hfixed

/-- The `i`-th cycle edge is the unordered pair of consecutive labelled
vertices. -/
private def cycleEdge (C : CycleSupport V) (i : Fin C.length) : Sym2 V :=
  s(C.verts i, C.verts (cycleNextIndex C i))

open scoped Classical in
/-- The indexed odd-cycle edge multipliers assign weight `1 / 2` to each
cycle edge occurrence. -/
private noncomputable def oddCycleEdgeMultiplier
    (C : CycleSupport V) : Sym2 V → ℝ :=
  fun e ↦ ∑ i : Fin C.length, if e = cycleEdge C i then (1 / 2 : ℝ) else 0

omit [Fintype V] in
/-- Every indexed cycle edge is an actual edge of `G` when `C` is
contained in `G`. -/
private lemma cycleEdge_mem_edgeSet
    (C : CycleSupport V) (hC : C.IsContainedIn G) (i : Fin C.length) :
    cycleEdge C i ∈ G.edgeSet := by
  classical
  -- The containment hypothesis is exactly the adjacency statement for consecutive cycle
  -- vertices, and `finRotate` agrees with the original modulo-successor index.
  have hnext :
      cycleNextIndex C i =
        ⟨(i.1 + 1) % C.length,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) C.length_ge_three)⟩ := by
    simp [cycleNextIndex, Fin.add_def]
  rw [cycleEdge, SimpleGraph.mem_edgeSet, hnext]
  exact hC i

omit [Fintype V] in
/-- The odd-cycle edge multipliers are coordinatewise nonnegative. -/
private lemma oddCycleEdgeMultiplier_nonneg
    (C : CycleSupport V) :
    ∀ e : Sym2 V, 0 ≤ oddCycleEdgeMultiplier C e := by
  classical
  intro e
  -- Each summand is either `0` or `1 / 2`.
  refine Finset.sum_nonneg ?_
  intro i hi
  by_cases h : e = cycleEdge C i
  · simp [h]
  · simp [h]

omit [Fintype V] in
/-- A nonzero odd-cycle edge multiplier can only occur on an actual edge
of `G`. -/
private lemma oddCycleEdgeMultiplier_support
    (C : CycleSupport V)
    (hC : C.IsContainedIn G) :
    ∀ e : Sym2 V, oddCycleEdgeMultiplier C e ≠ 0 → e ∈ G.edgeSet := by
  classical
  intro e he
  by_contra hedgenot
  have hnoMatch : ∀ i : Fin C.length, e ≠ cycleEdge C i := by
    intro i hi
    apply hedgenot
    rw [hi]
    exact cycleEdge_mem_edgeSet (G := G) C hC i
  have hzero : oddCycleEdgeMultiplier C e = 0 := by
    simp [oddCycleEdgeMultiplier, hnoMatch]
  exact he hzero

open scoped Classical in
/-- The sum of the odd-cycle edge multipliers is `|C| / 2`. -/
private lemma oddCycleEdgeMultiplier_sum
    (C : CycleSupport V) :
    ∑ e : Sym2 V, oddCycleEdgeMultiplier C e = (C.length : ℝ) / 2 := by
  classical
  -- Reindex the global `Sym2 V` sum by the cycle index family and collapse each inner singleton.
  calc
    ∑ e : Sym2 V, oddCycleEdgeMultiplier C e
        = ∑ e : Sym2 V, ∑ i : Fin C.length,
            if e = cycleEdge C i then (1 / 2 : ℝ) else 0 := by
              rfl
    _ = ∑ i : Fin C.length, ∑ e : Sym2 V,
            if e = cycleEdge C i then (1 / 2 : ℝ) else 0 := by
              rw [Finset.sum_comm]
    _ = ∑ i : Fin C.length, (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp
    _ = (C.length : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [div_eq_mul_inv]

omit [Fintype V] in
/-- A cycle vertex belongs to exactly the two incident indexed cycle
edges, written in the successor-facing `finRotate` normal form. -/
private lemma mem_cycleEdge_iff
    (C : CycleSupport V) (i j : Fin C.length) :
    C.verts j ∈ cycleEdge C i ↔ i = j ∨ cycleNextIndex C i = j := by
  classical
  rw [cycleEdge, Sym2.mem_iff]
  constructor
  · intro hmem
    rcases hmem with hmem | hmem
    · exact Or.inl (C.verts.injective hmem).symm
    · exact Or.inr (C.verts.injective hmem).symm
  · intro hmem
    rcases hmem with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (by rw [hmem])

omit [Fintype V] in
/-- Vertices outside the cycle support lie on no indexed cycle edge. -/
private lemma not_mem_cycleEdge_of_not_vertex
    (C : CycleSupport V) {v : V}
    (hv : v ∉ C.vertexFinset) (i : Fin C.length) :
    v ∉ cycleEdge C i := by
  classical
  -- Each cycle edge endpoint is one of the labelled vertices of `C`.
  intro hmem
  rw [cycleEdge, Sym2.mem_iff] at hmem
  rcases hmem with hmem | hmem
  · exact hv <| (CycleSupport.mem_vertexFinset_iff C).2 ⟨i, hmem.symm⟩
  · exact hv <| (CycleSupport.mem_vertexFinset_iff C).2 ⟨cycleNextIndex C i, hmem.symm⟩

open scoped Classical in
/-- The odd-cycle edge multipliers aggregate to the indicator of
`C.vertexFinset`. -/
private lemma oddCycleEdgeMultiplier_coefficients
    (C : CycleSupport V) :
    (fun v ↦ ∑ e : Sym2 V, (if v ∈ e then oddCycleEdgeMultiplier C e else 0)) =
      stableSetIndicator C.vertexFinset := by
  classical
  funext v
  by_cases hv : v ∈ C.vertexFinset
  · rcases (CycleSupport.mem_vertexFinset_iff C).1 hv with ⟨j, rfl⟩
    have hincident :
        ∀ i : Fin C.length,
          C.verts j ∈ cycleEdge C i ↔ i = j ∨ i = cyclePrevIndex C j := by
      intro i
      rw [mem_cycleEdge_iff]
      constructor
      · intro hmem
        rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr <| by
            calc
              i = cyclePrevIndex C (cycleNextIndex C i) := by
                rw [cyclePrevIndex_next]
              _ = cyclePrevIndex C j := by rw [hmem]
      · intro hmem
        rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr <| by
            calc
              cycleNextIndex C i = cycleNextIndex C (cyclePrevIndex C j) := by rw [hmem]
              _ = j := cycleNextIndex_prev C j
    have htwo :
        (∑ i : Fin C.length, if C.verts j ∈ cycleEdge C i then (1 / 2 : ℝ) else 0) = 1 := by
      have hfilter :
          (Finset.univ.filter fun i : Fin C.length ↦ C.verts j ∈ cycleEdge C i) =
            {j, cyclePrevIndex C j} := by
        ext i
        simp [hincident i]
      rw [← Finset.sum_filter, hfilter]
      have hcard : ({j, cyclePrevIndex C j} : Finset (Fin C.length)).card = 2 :=
        Finset.card_pair (cyclePrevIndex_ne C j).symm
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    -- Swapping the edge/index sums reduces the coefficient at `C.verts j` to its two
    -- incident `1 / 2` contributions.
    calc
      ∑ e : Sym2 V, (if C.verts j ∈ e then oddCycleEdgeMultiplier C e else 0)
          = ∑ e : Sym2 V, (if C.verts j ∈ e then
              ∑ i : Fin C.length, if e = cycleEdge C i then (1 / 2 : ℝ) else 0
            else 0) := by
              rfl
      _ = ∑ e : Sym2 V, ∑ i : Fin C.length,
            (if C.verts j ∈ e then if e = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              by_cases hmem : C.verts j ∈ e
              · simp [hmem]
              · simp [hmem]
      _ = ∑ i : Fin C.length, ∑ e : Sym2 V,
            (if C.verts j ∈ e then if e = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin C.length, (if C.verts j ∈ cycleEdge C i then (1 / 2 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hmem : C.verts j ∈ cycleEdge C i
            · rw [Finset.sum_eq_single (cycleEdge C i)]
              · simp [hmem]
              · intro x hx hxeq
                simp [hxeq]
              · simp
            · have hsum :
                (∑ x, if C.verts j ∈ x then if x = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) =
                  0 := by
                refine Finset.sum_eq_zero ?_
                intro x hx
                by_cases hxeq : x = cycleEdge C i
                · simp [hxeq, hmem]
                · simp [hxeq]
              simpa [hmem] using hsum
      _ = 1 := htwo
      _ = stableSetIndicator C.vertexFinset (C.verts j) := by
            simp [stableSetIndicator, CycleSupport.mem_vertexFinset_iff]
  · have hzero :
      (∑ i : Fin C.length, if v ∈ cycleEdge C i then (1 / 2 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [not_mem_cycleEdge_of_not_vertex (C := C) hv i]
    -- Outside the cycle support every incidence term vanishes, so the aggregated coefficient is
    -- the zero coordinate of the support indicator.
    calc
      ∑ e : Sym2 V, (if v ∈ e then oddCycleEdgeMultiplier C e else 0)
          = ∑ e : Sym2 V, (if v ∈ e then
              ∑ i : Fin C.length, if e = cycleEdge C i then (1 / 2 : ℝ) else 0
            else 0) := by
              rfl
      _ = ∑ e : Sym2 V, ∑ i : Fin C.length,
            (if v ∈ e then if e = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              by_cases hmem : v ∈ e
              · simp [hmem]
              · simp [hmem]
      _ = ∑ i : Fin C.length, ∑ e : Sym2 V,
            (if v ∈ e then if e = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin C.length, (if v ∈ cycleEdge C i then (1 / 2 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hmem : v ∈ cycleEdge C i
            · rw [Finset.sum_eq_single (cycleEdge C i)]
              · simp [hmem]
              · intro x hx hxeq
                simp [hxeq]
              · simp
            · have hsum :
                (∑ x, if v ∈ x then if x = cycleEdge C i then (1 / 2 : ℝ) else 0 else 0) = 0 := by
                refine Finset.sum_eq_zero ?_
                intro x hx
                by_cases hxeq : x = cycleEdge C i
                · simp [hxeq, hmem]
                · simp [hxeq]
              simpa [hmem] using hsum
      _ = 0 := hzero
      _ = stableSetIndicator C.vertexFinset v := by
            simp [stableSetIndicator, hv]

open scoped Classical in
/-- The floored total odd-cycle multiplier equals the odd-cycle
right-hand side. -/
private lemma oddCycleEdgeMultiplier_floor
    (C : CycleSupport V)
    (hodd : Odd C.length) :
    ((Int.floor (∑ e : Sym2 V, oddCycleEdgeMultiplier C e) : ℤ) : ℝ) =
      odd_cycle_inequality_rhs C := by
  classical
  rcases hodd.exists_bit1 with ⟨m, hm⟩
  -- Rewrite the odd length as `2 * m + 1`, then evaluate the floor of `m + 1/2`.
  rw [oddCycleEdgeMultiplier_sum, odd_cycle_inequality_rhs_eq, hm]
  have hhalf : ((((2 * m + 1 : ℕ) : ℝ) / 2)) = (m : ℝ) + (1 / 2 : ℝ) := by
    field_simp
    norm_num
  rw [hhalf, Int.floor_natCast_add]
  norm_num

end CyclicCountingHelpers

section ChvatalCountingHelpers

variable [Fintype V]

open scoped Classical in
/-- Exactly `W.width + 1` cyclic start indices place the labelled
vertex `j` inside a forward web block. -/
private lemma webForwardBlockStartCount
    (W : WebSupport V) (j : Fin W.length) :
    Fintype.card {i : Fin W.length // Fin.cyclicOffset i j ≤ W.width} = W.width + 1 := by
  classical
  obtain ⟨⟨_ | n, labels⟩, width, widthPos, bound⟩ := W
  · change 2 * width + 1 ≤ 0 at bound
    omega
  let W : WebSupport V := ⟨⟨n + 1, labels⟩, width, widthPos, bound⟩
  have hlen_pos : 0 < W.length := by
    exact Nat.succ_le_iff.mp (le_trans (by omega : 1 ≤ 2 * W.width + 1) W.width_bound)
  have hwidth_le : W.width + 1 ≤ W.length := by
    exact le_trans (by omega : W.width + 1 ≤ 2 * W.width + 1) W.width_bound
  let f : Fin (W.width + 1) → {i : Fin W.length // Fin.cyclicOffset i j ≤ W.width} :=
    fun a ↦
      let a' : Fin W.length := a.castLT (lt_of_lt_of_le a.2 hwidth_le)
      ⟨j - a', by
        -- The translated start `j - a` has cyclic offset exactly `a`.
        rw [Fin.cyclicOffset_eq_sub_val]
        have hcancel : j - (j - a') = a' := by
          abel
        rw [hcancel]
        exact Nat.le_of_lt_succ a.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      have hcast : (a.castLT (lt_of_lt_of_le a.2 hwidth_le) : Fin W.length) =
          b.castLT (lt_of_lt_of_le b.2 hwidth_le) := by
        have h := congrArg (fun t : Fin W.length ↦ j - t) hval
        simpa [f] using h
      apply Fin.ext
      exact congrArg (fun t : Fin W.length ↦ t.1) hcast
    · intro i
      let a : Fin (W.width + 1) := ⟨Fin.cyclicOffset i.1 j, Nat.lt_succ_of_le i.2⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      have haeq :
          (a.castLT (lt_of_lt_of_le a.2 hwidth_le) : Fin W.length) = j - i.1 := by
        apply Fin.ext
        change Fin.cyclicOffset i.1 j = (j - i.1).1
        exact Fin.cyclicOffset_eq_sub_val i.1 j
      have h := congrArg (fun t : Fin W.length ↦ j - t) haeq
      simpa [a, f] using h
  simpa using (Fintype.card_congr (Equiv.ofBijective f hf_bij)).symm

omit [Fintype V] in
/-- Summing the constant web multiplier `1 / (k + 1)` over the `n`
labelled web blocks has floored total `⌊n / (k + 1)⌋`. -/
private lemma webBlockMultiplier_floor
    (W : WebSupport V) :
    ((Int.floor (∑ _i : Fin W.length, (1 / (W.width + 1 : ℝ))) : ℤ) : ℝ) =
      WebSupport.inequalityRhs W := by
  classical
  -- Normalize the constant sum to the real division `W.length / (W.width + 1)`.
  have hsum :
      ∑ _i : Fin W.length, (1 / (W.width + 1 : ℝ)) =
        (W.length : ℝ) / (W.width + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, WebSupport.inequalityRhs_eq]
  have hfloor :
      Int.floor ((W.length : ℝ) / (W.width + 1 : ℝ)) =
        (W.length / (W.width + 1) : ℤ) := by
    calc
      Int.floor ((W.length : ℝ) / (W.width + 1 : ℝ))
          = Int.floor (W.length : ℝ) / (W.width + 1) := by
              simpa using (Int.floor_div_natCast (a := (W.length : ℝ)) (n := W.width + 1))
      _ = (W.length / (W.width + 1) : ℤ) := by
            rw [Int.floor_natCast]
  have hcast :
      (((W.length / (W.width + 1) : ℤ) : ℝ)) =
        ((W.length / (W.width + 1) : ℕ) : ℝ) := by
    have hdiv := (Int.natCast_div W.length (W.width + 1)).symm
    exact congrArg (fun z : ℤ ↦ (z : ℝ)) hdiv
  rw [hfloor]
  exact hcast

omit [Fintype V] in
/-- For an odd antihole support, summing the constant multiplier
`2 / (|H| - 1)` over the `|H|` cyclic clique candidates has floored total `2`. -/
private lemma antiholeCliqueMultiplier_floor
    (H : AntiholeSupport V)
    (hodd : Odd H.length) :
    ((Int.floor (∑ _i : Fin H.length, (2 / (H.length - 1 : ℝ))) : ℤ) : ℝ) = 2 := by
  classical
  rcases hodd.exists_bit1 with ⟨m, hm⟩
  have hlen_lower : 5 ≤ 2 * m + 1 := by
    simpa [hm] using H.length_ge_five
  have hm_two : 2 ≤ m := by
    omega
  have hm_pos : 0 < m := by
    exact lt_of_lt_of_le (by norm_num) hm_two
  have hm_real_pos : (0 : ℝ) < m := by
    exact_mod_cast hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hm_pos
  have hsum :
      ∑ _i : Fin H.length, (2 / (H.length - 1 : ℝ)) = (2 : ℝ) + 1 / m := by
    rw [hm]
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hm_ne]
  have hfrac_nonneg : 0 ≤ (1 : ℝ) / m := by
    positivity
  have hfrac_lt : (1 : ℝ) / m < 1 := by
    have hm_one_lt : (1 : ℝ) < m := by
      exact_mod_cast hm_two
    rw [div_lt_iff₀ hm_real_pos]
    nlinarith
  have hfrac_floor : Int.floor ((1 : ℝ) / m) = 0 := by
    exact (Int.floor_eq_zero_iff).2 ⟨hfrac_nonneg, hfrac_lt⟩
  have hfloor : Int.floor ((2 : ℝ) + 1 / m) = 2 := by
    rw [show ((2 : ℝ) + 1 / m) = ((2 : ℕ) : ℝ) + 1 / m by norm_num,
      Int.floor_natCast_add, hfrac_floor]
    norm_num
  rw [hsum, hfloor]
  norm_num

end ChvatalCountingHelpers

section ChvatalStatements

variable [Fintype V]

open scoped Classical in
/-- For an odd cycle support `C` contained in `G`, the odd-cycle inequality on
`C.vertexFinset` is a Chvatal inequality for the edge relaxation `Q(G)`. -/
theorem SimpleGraph.isEdgeRelaxationChvatalInequality_oddCycle
    (C : CycleSupport V)
    (hC : C.IsContainedIn G)
    (hodd : Odd C.length) :
    SimpleGraph.IsEdgeRelaxationChvatalInequality
      G
      (stableSetIndicator C.vertexFinset)
      (odd_cycle_inequality_rhs C) := by
  classical
  rw [SimpleGraph.isEdgeRelaxationChvatalInequality_iff]
  refine ⟨oddCycleEdgeMultiplier C, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The cycle certificate uses only nonnegative `1 / 2` edge multipliers.
    exact oddCycleEdgeMultiplier_nonneg (C := C)
  · -- Nonzero multipliers occur only on the actual cycle edges of `G`.
    exact oddCycleEdgeMultiplier_support (G := G) C hC
  · -- The slack function is identically zero.
    intro v
    simp
  · -- Each coefficient of the stable-set indicator is integral.
    intro v
    by_cases hv : v ∈ C.vertexFinset
    · exact ⟨1, by simp [stableSetIndicator, hv]⟩
    · exact ⟨0, by simp [stableSetIndicator, hv]⟩
  · -- The aggregated incidence vector is exactly the cycle-support indicator.
    simp [oddCycleEdgeMultiplier_coefficients]
  · -- The floored total multiplier is the odd-cycle right-hand side.
    exact (oddCycleEdgeMultiplier_floor C hodd).symm

open scoped Classical in
/-- The forward web block starting at `i` contains exactly the labelled
vertices whose forward offset from `i` is at most `W.width`. -/
private noncomputable def webForwardBlock
    (W : WebSupport V) (i : Fin W.length) : Finset V :=
  (Finset.univ.filter fun j : Fin W.length ↦ Fin.cyclicOffset i j ≤ W.width).map W.verts

omit [Fintype V] in
/-- A labelled vertex lies in the forward block from `i` exactly when
its cyclic offset from `i` is at most `W.width`. -/
private lemma mem_webForwardBlock_iff
    (W : WebSupport V) (i j : Fin W.length) :
    W.verts j ∈ webForwardBlock W i ↔ Fin.cyclicOffset i j ≤ W.width := by
  classical
  -- Unfold the filtered map and use injectivity of `W.verts` to recover the index condition.
  simp [webForwardBlock]

omit [Fintype V] in
/-- Two vertices lying in the same forward block have mutual cyclic
distance at most `W.width` in one direction. -/
private lemma cyclicOffset_le_of_common_webStart
    (W : WebSupport V) {i j k : Fin W.length}
    (hj : Fin.cyclicOffset i j ≤ W.width)
    (hk : Fin.cyclicOffset i k ≤ W.width) :
    Fin.cyclicOffset j k ≤ W.width ∨ Fin.cyclicOffset k j ≤ W.width := by
  classical
  obtain ⟨⟨_ | n, labels⟩, width, widthPos, bound⟩ := W
  · change 2 * width + 1 ≤ 0 at bound
    omega
  let W : WebSupport V := ⟨⟨n + 1, labels⟩, width, widthPos, bound⟩
  have hlen_pos : 0 < W.length := lt_of_lt_of_le (by omega) W.width_bound
  -- Normalize the two hypotheses first, then split on which difference is bounded.
  have hj' : (j - i).1 ≤ W.width := by
    simpa [Fin.cyclicOffset_eq_sub_val] using hj
  have hk' : (k - i).1 ≤ W.width := by
    simpa [Fin.cyclicOffset_eq_sub_val] using hk
  by_cases hkj : (k - j).1 ≤ W.width
  · left
    simpa [Fin.cyclicOffset_eq_sub_val] using hkj
  · right
    have hjk : (j - k).1 ≤ W.width := by
      fin_omega
    simpa [Fin.cyclicOffset_eq_sub_val] using hjk

omit [Fintype V] in
/-- Each forward web block is a clique of `G` when `W` is contained in
`G`. -/
private lemma webForwardBlock_isClique
    (W : WebSupport V) (hW : W.IsContainedIn G) (i : Fin W.length) :
    G.IsClique (webForwardBlock W i) := by
  classical
  -- Compare two block vertices through their common start index `i`, then invoke the web
  -- adjacency rule on the resulting bounded cyclic distance.
  intro a ha b hb hab
  rcases Finset.mem_map.mp ha with ⟨j, hj, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨k, hk, rfl⟩
  have hjle : Fin.cyclicOffset i j ≤ W.width := by
    simpa using (Finset.mem_filter.mp hj).2
  have hkle : Fin.cyclicOffset i k ≤ W.width := by
    simpa using (Finset.mem_filter.mp hk).2
  have hjk :
      Fin.cyclicOffset j k ≤ W.width ∨ Fin.cyclicOffset k j ≤ W.width :=
    cyclicOffset_le_of_common_webStart (W := W) hjle hkle
  have hne : j ≠ k := by
    intro hEq
    apply hab
    simp [hEq]
  exact hW j k hne hjk

omit [Fintype V] in
/-- Vertices outside `W.vertexFinset` do not belong to any forward web
block. -/
private lemma not_mem_webForwardBlock_of_not_vertex
    (W : WebSupport V) {v : V} (hv : v ∉ W.vertexFinset) (i : Fin W.length) :
    v ∉ webForwardBlock W i := by
  classical
  -- Every block vertex is one of the labelled vertices of `W`.
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨j, -, hj⟩
  exact hv ((WebSupport.mem_vertexFinset_iff W).2 ⟨j, hj⟩)

open scoped Classical in
/-- The web Chvatal certificate assigns multiplier `1 / (k + 1)` to
each forward block occurrence. -/
private noncomputable def webForwardBlockMultiplier
    (W : WebSupport V) : Finset V → ℝ :=
  fun K ↦ ∑ i : Fin W.length, if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0

omit [Fintype V] in
/-- The web block multipliers are coordinatewise nonnegative. -/
private lemma webForwardBlockMultiplier_nonneg
    (W : WebSupport V) :
    ∀ K : Finset V, 0 ≤ webForwardBlockMultiplier W K := by
  classical
  have hconst_nonneg : 0 ≤ (1 / (W.width + 1 : ℝ)) := by
    have hden_pos : (0 : ℝ) < W.width + 1 := by
      positivity
    positivity
  intro K
  -- Every indexed contribution is either `0` or the positive constant `1 / (k + 1)`.
  refine Finset.sum_nonneg ?_
  intro i hi
  by_cases hEq : K = webForwardBlock W i
  · simpa [hEq] using hconst_nonneg
  · simp [hEq]

/-- A nonzero web multiplier can only occur on a clique of `G`. -/
private lemma webForwardBlockMultiplier_support
    (W : WebSupport V) (hW : W.IsContainedIn G) :
    ∀ K : Finset V, webForwardBlockMultiplier W K ≠ 0 → G.IsClique K := by
  classical
  intro K hK
  by_contra hnotClique
  have hnoMatch : ∀ i : Fin W.length, K ≠ webForwardBlock W i := by
    intro i hEq
    apply hnotClique
    simpa [hEq] using webForwardBlock_isClique (G := G) W hW i
  have hzero : webForwardBlockMultiplier W K = 0 := by
    simp [webForwardBlockMultiplier, hnoMatch]
  exact hK hzero

open scoped Classical in
/-- For a fixed start index `i`, summing over all clique variables
collapses to the single forward block `webForwardBlock W i`. -/
private lemma webForwardBlockMultiplier_inner
    (W : WebSupport V) (i : Fin W.length) (v : V) :
    ∑ K : Finset V,
      (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
        (if v ∈ K then 1 else 0) =
      if v ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0 := by
  classical
  by_cases hmem : v ∈ webForwardBlock W i
  · -- Only the exact forward block contributes, and there it contributes the constant multiplier.
    rw [Finset.sum_eq_single (webForwardBlock W i)]
    · simp [hmem]
    · intro K hK hne
      simp [hne]
    · simp
  · -- If `v` is outside the block, every clique term vanishes.
    have hsum :
        (∑ K : Finset V,
          (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
            (if v ∈ K then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro K hK
      by_cases hEq : K = webForwardBlock W i
      · simp [hEq, hmem]
      · simp [hEq]
    simpa [hmem] using hsum

open scoped Classical in
/-- A labelled web vertex receives total coefficient one from the
forward-block multipliers. -/
private lemma webForwardBlockCoefficientAtLabel
    (W : WebSupport V) (j : Fin W.length) :
    ∑ i : Fin W.length,
      (if W.verts j ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) = 1 := by
  classical
  have hden_ne : (W.width + 1 : ℝ) ≠ 0 := by
    positivity
  -- Rewrite the direct coefficient sum to the filtered starts containing `j`.
  calc
    ∑ i : Fin W.length,
        (if W.verts j ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0)
      = Finset.sum
          (((Finset.univ : Finset (Fin W.length)).filter
            fun i : Fin W.length ↦ Fin.cyclicOffset i j ≤ W.width))
          (fun _ : Fin W.length ↦ (1 / (W.width + 1 : ℝ))) := by
            simpa [mem_webForwardBlock_iff] using
              (Finset.sum_filter
                (s := (Finset.univ : Finset (Fin W.length)))
                (p := fun i : Fin W.length ↦ Fin.cyclicOffset i j ≤ W.width)
                (f := fun _ : Fin W.length ↦ (1 / (W.width + 1 : ℝ)))).symm
    _ = ∑ i : {i : Fin W.length // Fin.cyclicOffset i j ≤ W.width},
          (1 / (W.width + 1 : ℝ)) := by
            simpa using
              (Finset.sum_subtype_eq_sum_filter
                (s := (Finset.univ : Finset (Fin W.length)))
                (p := fun i : Fin W.length ↦ Fin.cyclicOffset i j ≤ W.width)
                (f := fun _ : Fin W.length ↦ (1 / (W.width + 1 : ℝ)))).symm
    _ = (W.width + 1 : ℝ) * (1 / (W.width + 1 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, webForwardBlockStartCount (W := W) j]
    _ = 1 := by
          field_simp [hden_ne]

open scoped Classical in
/-- The aggregated web block coefficients equal the indicator of the
web support. -/
private lemma webForwardBlockMultiplier_coefficients
    (W : WebSupport V) :
    (fun v ↦ ∑ K : Finset V,
      webForwardBlockMultiplier W K * (if v ∈ K then 1 else 0)) =
      stableSetIndicator W.vertexFinset := by
  classical
  funext v
  by_cases hv : v ∈ W.vertexFinset
  · rcases (WebSupport.mem_vertexFinset_iff W).1 hv with ⟨j, rfl⟩
    -- For a support vertex, the coefficient is the constant block weight times the number of
    -- starts whose forward block contains that vertex.
    calc
      ∑ K : Finset V, webForwardBlockMultiplier W K * (if W.verts j ∈ K then 1 else 0)
          = ∑ K : Finset V,
              (∑ i : Fin W.length,
                (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
                  (if W.verts j ∈ K then 1 else 0)) := by
                simp [webForwardBlockMultiplier]
      _ = ∑ i : Fin W.length, ∑ K : Finset V,
            (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
              (if W.verts j ∈ K then 1 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin W.length,
            if W.verts j ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact webForwardBlockMultiplier_inner (W := W) i (W.verts j)
      _ = 1 := webForwardBlockCoefficientAtLabel (W := W) j
      _ = stableSetIndicator W.vertexFinset (W.verts j) := by
            simp [stableSetIndicator, WebSupport.mem_vertexFinset_iff]
  · -- Outside the support every forward block term vanishes, so the coefficient is zero.
    have hzero :
        ∑ i : Fin W.length,
          (if v ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [not_mem_webForwardBlock_of_not_vertex (W := W) hv i]
    calc
      ∑ K : Finset V, webForwardBlockMultiplier W K * (if v ∈ K then 1 else 0)
          = ∑ K : Finset V,
              (∑ i : Fin W.length,
                (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
                  (if v ∈ K then 1 else 0)) := by
                simp [webForwardBlockMultiplier]
      _ = ∑ i : Fin W.length, ∑ K : Finset V,
            (if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0) *
              (if v ∈ K then 1 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin W.length,
            if v ∈ webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact webForwardBlockMultiplier_inner (W := W) i v
      _ = 0 := hzero
      _ = stableSetIndicator W.vertexFinset v := by
            simp [stableSetIndicator, hv]

open scoped Classical in
/-- The total web block multiplier is the constant multiplier summed
over all labelled starts. -/
private lemma webForwardBlockMultiplier_sum
    (W : WebSupport V) :
    ∑ K : Finset V, webForwardBlockMultiplier W K =
      ∑ i : Fin W.length, (1 / (W.width + 1 : ℝ)) := by
  classical
  -- Swap the sums and collapse each inner singleton over `Finset V`.
  calc
    ∑ K : Finset V, webForwardBlockMultiplier W K
        = ∑ K : Finset V,
            ∑ i : Fin W.length,
              if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0 := by
              rfl
    _ = ∑ i : Fin W.length, ∑ K : Finset V,
          if K = webForwardBlock W i then (1 / (W.width + 1 : ℝ)) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ i : Fin W.length, (1 / (W.width + 1 : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp

/-- The `a`-th positive even cyclic offset used in the odd antihole
clique certificate. -/
private def antiholeShift
    (H : AntiholeSupport V) (a : Fin ((H.length - 1) / 2)) : Fin H.length :=
  ⟨2 * (a.1 + 1), by
    -- The `((H.length - 1) / 2)` choices give exactly the positive even offsets below `H.length`.
    have ha : a.1 < (H.length - 1) / 2 := a.2
    omega⟩

open scoped Classical in
/-- The alternating clique starting at `i` consists of the labelled
vertices at positive even offsets from `i`. -/
private noncomputable def antiholeAlternatingClique
    (H : AntiholeSupport V) (i : Fin H.length) : Finset V :=
  Finset.univ.image fun a : Fin ((H.length - 1) / 2) ↦ H.verts (i + antiholeShift H a)

omit [Fintype V] in
/-- A labelled vertex belongs to the alternating antihole clique
starting at `i` exactly when it is reached by one of the chosen even offsets. -/
private lemma mem_antiholeAlternatingClique_iff
    (H : AntiholeSupport V) (i j : Fin H.length) :
    H.verts j ∈ antiholeAlternatingClique H i ↔
      ∃ a : Fin ((H.length - 1) / 2), i + antiholeShift H a = j := by
  classical
  -- Unfold the image owner and use injectivity of the antihole labelling.
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨a, -, ha⟩
    exact ⟨a, H.verts.injective ha⟩
  · rintro ⟨a, rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

omit [Fintype V] in
/-- The positive even offsets used in the antihole certificate are
pairwise distinct. -/
private lemma antiholeShift_injective
    (H : AntiholeSupport V) :
    Function.Injective (antiholeShift H) := by
  classical
  intro a b hab
  apply Fin.ext
  have hval := congrArg Fin.val hab
  simp [antiholeShift] at hval
  omega

/-- Translating both indices by the same cyclic start does not change
their forward cyclic offset. -/
private lemma cyclic_offset_add_left {m : ℕ} [NeZero m]
    (i j k : Fin m) :
    Fin.cyclicOffset (i + j) (i + k) = Fin.cyclicOffset j k := by
  classical
  -- Move the comparison entirely to modular subtraction in `Fin m`.
  rw [Fin.cyclicOffset_eq_sub_val, Fin.cyclicOffset_eq_sub_val]
  exact congrArg Fin.val (by abel : (i + k) - (i + j) = k - j)

omit [Fintype V] in
/-- Each alternating antihole clique is a clique of `G` under the
contained-antihole hypothesis. -/
private lemma antiholeAlternatingClique_isClique
    (H : AntiholeSupport V) (hH : H.IsContainedIn G) (i : Fin H.length) :
    G.IsClique (antiholeAlternatingClique H i) := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length :=
    lt_of_lt_of_le (by decide : 0 < 5) H.length_ge_five
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, -, rfl⟩
  have hab : a ≠ b := by
    intro hab
    apply huv
    simp [hab]
  have hab_idx :
      i + antiholeShift H a ≠ i + antiholeShift H b := by
    intro hij
    exact huv (congrArg H.verts hij)
  have hforw_shift :
      2 ≤ Fin.cyclicOffset (antiholeShift H a) (antiholeShift H b) := by
    rw [Fin.cyclicOffset_eq_sub_val]
    simp [antiholeShift]
    fin_omega
  have hback_shift :
      2 ≤ Fin.cyclicOffset (antiholeShift H b) (antiholeShift H a) := by
    rw [Fin.cyclicOffset_eq_sub_val]
    simp [antiholeShift]
    fin_omega
  have hforw :
      2 ≤ Fin.cyclicOffset (i + antiholeShift H a) (i + antiholeShift H b) := by
    rw [cyclic_offset_add_left]
    exact hforw_shift
  have hback :
      2 ≤ Fin.cyclicOffset (i + antiholeShift H b) (i + antiholeShift H a) := by
    rw [cyclic_offset_add_left]
    exact hback_shift
  exact hH (i + antiholeShift H a) (i + antiholeShift H b) hab_idx hforw hback

omit [Fintype V] in
/-- Vertices outside `H.vertexFinset` do not belong to any alternating
antihole clique. -/
private lemma not_mem_antiholeAlternatingClique_of_not_vertex
    (H : AntiholeSupport V) {v : V} (hv : v ∉ H.vertexFinset) (i : Fin H.length) :
    v ∉ antiholeAlternatingClique H i := by
  classical
  -- Every alternating clique vertex is one of the labelled vertices of `H`.
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨a, -, ha⟩
  exact hv ((AntiholeSupport.mem_vertexFinset_iff H).2 ⟨i + antiholeShift H a, ha⟩)

open scoped Classical in
/-- Exactly `((H.length - 1) / 2)` cyclic starts place the labelled
vertex `j` inside an alternating antihole clique. -/
private lemma antiholeAlternatingCliqueStartCount
    (H : AntiholeSupport V) (j : Fin H.length) :
    Fintype.card {i : Fin H.length // H.verts j ∈ antiholeAlternatingClique H i} =
      (H.length - 1) / 2 := by
  classical
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length := by
    exact lt_of_lt_of_le (by decide : 0 < 5) H.length_ge_five
  let f : Fin ((H.length - 1) / 2) →
      {i : Fin H.length // H.verts j ∈ antiholeAlternatingClique H i} :=
    fun a ↦
      ⟨j - antiholeShift H a, by
        -- The translated start reaches `j` by the chosen positive even offset `a`.
        refine (mem_antiholeAlternatingClique_iff H (j - antiholeShift H a) j).2 ?_
        refine ⟨a, ?_⟩
        abel⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      have hshift : antiholeShift H a = antiholeShift H b := by
        have h := congrArg (fun t : Fin H.length ↦ j - t) hval
        simpa [f] using h
      exact antiholeShift_injective (H := H) hshift
    · intro i
      rcases (mem_antiholeAlternatingClique_iff H i.1 j).1 i.2 with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      have h := congrArg (fun t : Fin H.length ↦ t - antiholeShift H a) ha
      simpa [f] using h.symm
  simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective f hf_bij)).symm

open scoped Classical in
/-- The antihole Chvátal certificate assigns the constant multiplier
`2 / (H.length - 1)` to each alternating clique occurrence. -/
private noncomputable def antiholeAlternatingCliqueMultiplier
    (H : AntiholeSupport V) : Finset V → ℝ :=
  fun K ↦ ∑ i : Fin H.length,
    if K = antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0

omit [Fintype V] in
/-- The alternating-antihole clique multipliers are coordinatewise
nonnegative. -/
private lemma antiholeAlternatingCliqueMultiplier_nonneg
    (H : AntiholeSupport V) :
    ∀ K : Finset V, 0 ≤ antiholeAlternatingCliqueMultiplier H K := by
  classical
  have hconst_nonneg : 0 ≤ (2 / (H.length - 1 : ℝ)) := by
    have hlen_one_le : (1 : ℝ) ≤ H.length := by
      exact_mod_cast (le_trans (by decide : 1 ≤ 5) H.length_ge_five)
    have hden_nonneg : 0 ≤ (H.length : ℝ) - 1 := by
      linarith
    exact div_nonneg (by norm_num) hden_nonneg
  intro K
  refine Finset.sum_nonneg ?_
  intro i hi
  by_cases hEq : K = antiholeAlternatingClique H i
  · simpa [hEq] using hconst_nonneg
  · simp [hEq]

omit [Fintype V] in
/-- A nonzero alternating-antihole multiplier can only occur on a
clique of `G`. -/
private lemma antiholeAlternatingCliqueMultiplier_support
    (H : AntiholeSupport V) (hH : H.IsContainedIn G) :
    ∀ K : Finset V, antiholeAlternatingCliqueMultiplier H K ≠ 0 → G.IsClique K := by
  classical
  intro K hK
  by_contra hnotClique
  have hnoMatch : ∀ i : Fin H.length, K ≠ antiholeAlternatingClique H i := by
    intro i hEq
    apply hnotClique
    simpa [hEq] using antiholeAlternatingClique_isClique (G := G) H hH i
  have hzero : antiholeAlternatingCliqueMultiplier H K = 0 := by
    simp [antiholeAlternatingCliqueMultiplier, hnoMatch]
  exact hK hzero

open scoped Classical in
/-- For a fixed start index `i`, summing over all clique variables
collapses to the single alternating clique `antiholeAlternatingClique H i`. -/
private lemma antiholeAlternatingCliqueMultiplier_inner
    (H : AntiholeSupport V) (i : Fin H.length) (v : V) :
    ∑ K : Finset V,
      (if K = antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0) *
        (if v ∈ K then 1 else 0) =
      if v ∈ antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0 := by
  classical
  by_cases hmem : v ∈ antiholeAlternatingClique H i
  · rw [Finset.sum_eq_single (antiholeAlternatingClique H i)]
    · simp [hmem]
    · intro K hK hne
      simp [hne]
    · simp
  · have hsum :
      (∑ K : Finset V,
        (if K = antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0) *
          (if v ∈ K then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro K hK
        by_cases hEq : K = antiholeAlternatingClique H i
        · simp [hEq, hmem]
        · simp [hEq]
    simpa [hmem] using hsum

open scoped Classical in
/-- A labelled antihole vertex receives total coefficient one from the
alternating-clique multipliers. -/
private lemma antiholeAlternatingCliqueCoefficientAtLabel
    (H : AntiholeSupport V) (hodd : Odd H.length) (j : Fin H.length) :
    ∑ i : Fin H.length,
      (if H.verts j ∈ antiholeAlternatingClique H i then
        (2 / (H.length - 1 : ℝ)) else 0) = 1 := by
  classical
  have hden_ne : (H.length - 1 : ℝ) ≠ 0 := by
    have hlen_gt_one : (1 : ℝ) < H.length := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 5) H.length_ge_five)
    linarith
  calc
    ∑ i : Fin H.length,
        (if H.verts j ∈ antiholeAlternatingClique H i then
          (2 / (H.length - 1 : ℝ)) else 0)
      = Finset.sum
          (((Finset.univ : Finset (Fin H.length)).filter
            fun i : Fin H.length ↦ H.verts j ∈ antiholeAlternatingClique H i))
          (fun _ : Fin H.length ↦ (2 / (H.length - 1 : ℝ))) := by
            simpa using
              (Finset.sum_filter
                (s := (Finset.univ : Finset (Fin H.length)))
                (p := fun i : Fin H.length ↦ H.verts j ∈ antiholeAlternatingClique H i)
                (f := fun _ : Fin H.length ↦ (2 / (H.length - 1 : ℝ)))).symm
    _ = ∑ i : {i : Fin H.length // H.verts j ∈ antiholeAlternatingClique H i},
          (2 / (H.length - 1 : ℝ)) := by
            simpa using
              (Finset.sum_subtype_eq_sum_filter
                (s := (Finset.univ : Finset (Fin H.length)))
                (p := fun i : Fin H.length ↦ H.verts j ∈ antiholeAlternatingClique H i)
                (f := fun _ : Fin H.length ↦ (2 / (H.length - 1 : ℝ)))).symm
    _ = (((H.length - 1) / 2 : ℕ) : ℝ) * (2 / (H.length - 1 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, antiholeAlternatingCliqueStartCount (H := H) j]
    _ = 1 := by
          rcases hodd.exists_bit1 with ⟨m, hm⟩
          have hlen_lower : 5 ≤ 2 * m + 1 := by
            simpa [hm] using H.length_ge_five
          have hm_pos : 0 < m := by
            omega
          have hm_ne : (m : ℝ) ≠ 0 := by
            exact_mod_cast Nat.ne_of_gt hm_pos
          rw [hm]
          norm_num
          field_simp [hm_ne]

open scoped Classical in
/-- The aggregated alternating-antihole clique coefficients equal the
indicator of `H.vertexFinset` when `H.length` is odd. -/
private lemma antiholeAlternatingCliqueMultiplier_coefficients
    (H : AntiholeSupport V)
    (hodd : Odd H.length) :
    (fun v ↦ ∑ K : Finset V,
      antiholeAlternatingCliqueMultiplier H K * (if v ∈ K then 1 else 0)) =
      stableSetIndicator H.vertexFinset := by
  classical
  funext v
  by_cases hv : v ∈ H.vertexFinset
  · rcases (AntiholeSupport.mem_vertexFinset_iff H).1 hv with ⟨j, rfl⟩
    calc
      ∑ K : Finset V,
          antiholeAlternatingCliqueMultiplier H K *
            (if H.verts j ∈ K then 1 else 0)
          = ∑ K : Finset V,
              (∑ i : Fin H.length,
                (if K = antiholeAlternatingClique H i
                  then (2 / (H.length - 1 : ℝ)) else 0) *
                  (if H.verts j ∈ K then 1 else 0)) := by
                simp [antiholeAlternatingCliqueMultiplier]
      _ = ∑ i : Fin H.length, ∑ K : Finset V,
            (if K = antiholeAlternatingClique H i
              then (2 / (H.length - 1 : ℝ)) else 0) *
              (if H.verts j ∈ K then 1 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin H.length,
            if H.verts j ∈ antiholeAlternatingClique H i then
              (2 / (H.length - 1 : ℝ)) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact antiholeAlternatingCliqueMultiplier_inner H i (H.verts j)
      _ = 1 := antiholeAlternatingCliqueCoefficientAtLabel (H := H) hodd j
      _ = stableSetIndicator H.vertexFinset (H.verts j) := by
            simp [stableSetIndicator, AntiholeSupport.mem_vertexFinset_iff]
  · have hzero :
      ∑ i : Fin H.length,
        (if v ∈ antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [not_mem_antiholeAlternatingClique_of_not_vertex (H := H) hv i]
    calc
      ∑ K : Finset V,
          antiholeAlternatingCliqueMultiplier H K * (if v ∈ K then 1 else 0)
          = ∑ K : Finset V,
              (∑ i : Fin H.length,
                (if K = antiholeAlternatingClique H i
                  then (2 / (H.length - 1 : ℝ)) else 0) *
                  (if v ∈ K then 1 else 0)) := by
                simp [antiholeAlternatingCliqueMultiplier]
      _ = ∑ i : Fin H.length, ∑ K : Finset V,
            (if K = antiholeAlternatingClique H i
              then (2 / (H.length - 1 : ℝ)) else 0) *
              (if v ∈ K then 1 else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ i : Fin H.length,
            if v ∈ antiholeAlternatingClique H i then
              (2 / (H.length - 1 : ℝ)) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact antiholeAlternatingCliqueMultiplier_inner H i v
      _ = 0 := hzero
      _ = stableSetIndicator H.vertexFinset v := by
            simp [stableSetIndicator, hv]

open scoped Classical in
/-- The total alternating-antihole multiplier is the constant
multiplier summed over all cyclic starts. -/
private lemma antiholeAlternatingCliqueMultiplier_sum
    (H : AntiholeSupport V) :
    ∑ K : Finset V, antiholeAlternatingCliqueMultiplier H K =
      ∑ i : Fin H.length, (2 / (H.length - 1 : ℝ)) := by
  classical
  calc
    ∑ K : Finset V, antiholeAlternatingCliqueMultiplier H K
        = ∑ K : Finset V,
            ∑ i : Fin H.length,
              if K = antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0 := by
              rfl
    _ = ∑ i : Fin H.length, ∑ K : Finset V,
          if K = antiholeAlternatingClique H i then (2 / (H.length - 1 : ℝ)) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ i : Fin H.length, (2 / (H.length - 1 : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp

open scoped Classical in
/-- For an odd antihole support `H` contained in `G`, the antihole inequality
`∑_{v ∈ H.vertexFinset} x_v ≤ 2` is a Chvatal inequality for the clique relaxation `K(G)`. -/
theorem SimpleGraph.isCliqueRelaxationChvatalInequality_antihole
    (H : AntiholeSupport V)
    (hH : H.IsContainedIn G)
    (hodd : Odd H.length) :
    SimpleGraph.IsCliqueRelaxationChvatalInequality
      G
      (stableSetIndicator H.vertexFinset)
      2 := by
  classical
  rw [SimpleGraph.isCliqueRelaxationChvatalInequality_iff]
  refine ⟨antiholeAlternatingCliqueMultiplier H, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The certificate uses only the nonnegative constant multiplier `2 / (H.length - 1)`.
    exact antiholeAlternatingCliqueMultiplier_nonneg H
  · -- Any nonzero multiplier comes from one alternating antihole clique, hence from a clique of
    -- `G`.
    exact antiholeAlternatingCliqueMultiplier_support (G := G) H hH
  · -- The slack vector is identically zero.
    intro v
    simp
  · -- Each coefficient of the support indicator is integral.
    intro v
    by_cases hv : v ∈ H.vertexFinset
    · exact ⟨1, by simp [stableSetIndicator, hv]⟩
    · exact ⟨0, by simp [stableSetIndicator, hv]⟩
  · -- The aggregated clique coefficients recover exactly the antihole-support indicator.
    ext v
    simpa using congrFun (antiholeAlternatingCliqueMultiplier_coefficients (H := H) hodd) v
  · -- The floored total multiplier is the antihole right-hand side `2`.
    rw [antiholeAlternatingCliqueMultiplier_sum H]
    exact (antiholeCliqueMultiplier_floor H hodd).symm

open scoped Classical in
/-- If `W` is a contained web support `W_n^k` in `G` and `n` is not divisible
by `k + 1`, then the web inequality on `W.vertexFinset` is a Chvatal inequality for the clique
relaxation `K(G)`. -/
theorem SimpleGraph.isCliqueRelaxationChvatalInequality_web
    (W : WebSupport V)
    (hW : W.IsContainedIn G)
    (hndiv : ¬ (W.width + 1 ∣ W.length)) :
    SimpleGraph.IsCliqueRelaxationChvatalInequality
      G
      (stableSetIndicator W.vertexFinset)
      (WebSupport.inequalityRhs W) := by
  classical
  rw [SimpleGraph.isCliqueRelaxationChvatalInequality_iff]
  refine ⟨webForwardBlockMultiplier W, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The forward-block certificate uses only the nonnegative constant multiplier `1 / (k + 1)`.
    exact webForwardBlockMultiplier_nonneg (W := W)
  · -- Any nonzero multiplier comes from one of the forward blocks, hence from a clique of `G`.
    exact webForwardBlockMultiplier_support (G := G) W hW
  · -- The slack vector is identically zero.
    intro v
    simp
  · -- The support indicator has integral `0/1` coordinates.
    intro v
    by_cases hv : v ∈ W.vertexFinset
    · exact ⟨1, by simp [stableSetIndicator, hv]⟩
    · exact ⟨0, by simp [stableSetIndicator, hv]⟩
  · -- Summing the forward-block incidences recovers the support indicator of `W`.
    ext v
    simpa using congrFun (webForwardBlockMultiplier_coefficients (W := W)) v
  · -- The floored total multiplier is exactly the web right-hand side `⌊n / (k + 1)⌋`.
    symm
    rw [webForwardBlockMultiplier_sum W]
    exact webBlockMultiplier_floor W

end ChvatalStatements

end
