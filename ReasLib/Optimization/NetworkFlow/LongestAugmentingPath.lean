/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.AugmentingPathAlgorithm
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A longest augmenting-path counterexample

In a four-vertex network with four outer arcs of capacity `u` and a middle arc
of capacity one, two three-arc residual paths alternate in using the middle arc
forward and backward. Each chosen path is longest among the simple residual
source-to-sink paths at that stage.

The run first terminates after `2 * u` augmentations. For positive `u`, this gives
an exponential lower bound in the binary encoding length of the varying capacity.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.12.
-/

public section

namespace NetworkFlow.LongestAugmentingPath

/-- The vertices of the fixed four-node network used in the longest-augmenting-path
counterexample. -/
inductive Vertex
  | s
  | v
  | w
  | t
  deriving DecidableEq, Repr

protected abbrev Vertex.enumList : List Vertex := [Vertex.s, Vertex.v, Vertex.w, Vertex.t]

protected theorem Vertex.enumList_getElem?_ctorIdx_eq (x : Vertex) :
    Vertex.enumList[Vertex.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Vertex.enumList_nodup : Vertex.enumList.Nodup := by
  apply List.Nodup.of_map Vertex.ctorIdx
  have h : List.map Vertex.ctorIdx Vertex.enumList = List.range 4 := rfl
  exact h ▸ List.nodup_range

instance instFintypeVertex : Fintype Vertex where
  elems := Finset.mk Vertex.enumList (Multiset.coe_nodup.mpr Vertex.enumList_nodup)
  complete x :=
    Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨Vertex.ctorIdx x, Vertex.enumList_getElem?_ctorIdx_eq x⟩))

/-- The five forward arcs of the fixed network. -/
inductive Arc
  | sv
  | sw
  | vw
  | vt
  | wt
  deriving DecidableEq, Repr

protected abbrev Arc.enumList : List Arc := [Arc.sv, Arc.sw, Arc.vw, Arc.vt, Arc.wt]

protected theorem Arc.enumList_getElem?_ctorIdx_eq (x : Arc) :
    Arc.enumList[Arc.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Arc.enumList_nodup : Arc.enumList.Nodup := by
  apply List.Nodup.of_map Arc.ctorIdx
  have h : List.map Arc.ctorIdx Arc.enumList = List.range 5 := rfl
  exact h ▸ List.nodup_range

instance instFintypeArc : Fintype Arc where
  elems := Finset.mk Arc.enumList (Multiset.coe_nodup.mpr Arc.enumList_nodup)
  complete x :=
    Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨Arc.ctorIdx x, Arc.enumList_getElem?_ctorIdx_eq x⟩))

/-- The four simple residual `s,t`-paths that can appear in the fixed counterexample network. The
paths `zig` and `zag` have length `3`, while `upper` and `lower` have length `2`. -/
inductive Path
  | upper
  | lower
  | zig
  | zag
  deriving DecidableEq, Repr

protected abbrev Path.enumList : List Path := [Path.upper, Path.lower, Path.zig, Path.zag]

protected theorem Path.enumList_getElem?_ctorIdx_eq (x : Path) :
    Path.enumList[Path.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Path.enumList_nodup : Path.enumList.Nodup := by
  apply List.Nodup.of_map Path.ctorIdx
  have h : List.map Path.ctorIdx Path.enumList = List.range 4 := rfl
  exact h ▸ List.nodup_range

instance instFintypePath : Fintype Path where
  elems := Finset.mk Path.enumList (Multiset.coe_nodup.mpr Path.enumList_nodup)
  complete x :=
    Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨Path.ctorIdx x, Path.enumList_getElem?_ctorIdx_eq x⟩))

open Arc Path Vertex

/-- The starting vertex of each original arc. -/
@[expose]
def tail : Arc → Vertex
  | .sv => s
  | .sw => s
  | .vw => v
  | .vt => v
  | .wt => w

/-- The ending vertex of each original arc. -/
@[expose]
def head : Arc → Vertex
  | .sv => v
  | .sw => w
  | .vw => w
  | .vt => t
  | .wt => t

/-- The capacities of the fixed network are `u,u,1,u,u` on the five forward
arcs. -/
@[expose]
def capacity (u : ℕ) : Arc → ℝ
  | .sv => u
  | .sw => u
  | .vw => 1
  | .vt => u
  | .wt => u

/-- The four simple residual `s,t` paths as lists of oriented original arcs. The path
`zag` traverses the middle arc backward, from `w` to `v`. -/
@[expose]
def path :
    Path → List (ResidualArc Arc)
  | .upper => [⟨.sv, .forward⟩, ⟨.vt, .forward⟩]
  | .lower => [⟨.sw, .forward⟩, ⟨.wt, .forward⟩]
  | .zig => [⟨.sv, .forward⟩, ⟨.vw, .forward⟩, ⟨.wt, .forward⟩]
  | .zag => [⟨.sw, .forward⟩, ⟨.vw, .backward⟩, ⟨.vt, .forward⟩]

/-- The explicit flow after `k` augmentations along the alternating three-arc paths. After every
even number of steps the middle arc carries flow `0`; after every odd number of steps it carries
flow `1`. -/
@[expose]
def flowAfter (k : ℕ) : Arc → ℝ :=
  let q := k / 2
  let r := k % 2
  fun a ↦ match a with
    | .sv => q + r
    | .sw => q
    | .vw => r
    | .vt => q
    | .wt => q + r

/-- The residual bottleneck of one of the four simple `s,t` paths in the network
under a given flow, computed from the canonical residual-arc capacity owner. -/
@[expose]
def pathResidualCapacity
    (u : ℕ) (x : Arc → ℝ) :
    Path → ℝ
  | .upper =>
      min (residual_arc_capacity (capacity u) x ⟨.sv, .forward⟩)
        (residual_arc_capacity (capacity u) x ⟨.vt, .forward⟩)
  | .lower =>
      min (residual_arc_capacity (capacity u) x ⟨.sw, .forward⟩)
        (residual_arc_capacity (capacity u) x ⟨.wt, .forward⟩)
  | .zig =>
      min (residual_arc_capacity (capacity u) x ⟨.sv, .forward⟩)
        (min
          (residual_arc_capacity (capacity u) x ⟨.vw, .forward⟩)
          (residual_arc_capacity (capacity u) x ⟨.wt, .forward⟩))
  | .zag =>
      min (residual_arc_capacity (capacity u) x ⟨.sw, .forward⟩)
        (min
          (residual_arc_capacity (capacity u) x ⟨.vw, .backward⟩)
          (residual_arc_capacity (capacity u) x ⟨.vt, .forward⟩))

/-- The designated longest augmenting path alternates between the forward three-arc path
`s-v-w-t` and the three-arc residual path `s-w-v-t`. -/
@[expose]
def chosenPath (k : ℕ) : Path :=
  if k % 2 = 0 then .zig else .zag

/-- At stage `k`, the flow is feasible, the computed bottleneck is attained along the chosen
longest simple residual `s,t`-path, and augmenting by that bottleneck gives the next flow. -/
@[expose]
def StepSpec (u k : ℕ) : Prop :=
  let c := capacity u
  let x := flowAfter k
  let Pname := chosenPath k
  let P := path Pname
  let ε := pathResidualCapacity u x Pname
  IsFeasibleSTFlow tail head s t c x ∧
    NetworkFlow.IsBottleneckAugmentation tail head s t c x P ε ∧
    IsLongestSimpleResidualSTPath tail head c x s t P ∧
    augment_flow x ε P = flowAfter (k + 1)

/-- The varying part of the input size for the family, namely the binary encoding
length of the integer capacity parameter `u` on this fixed digraph. -/
@[expose]
def inputSize (u : ℕ) : ℕ :=
  Nat.log2 u + 1

/-- The explicit stage-indexed flow family for the run, truncated at the terminal
stage `2u`. -/
@[expose]
def flows (u : ℕ) : ℕ → Arc → ℝ :=
  fun n ↦ flowAfter (min n (2 * u))

/-- The chosen residual path at stage `n` of the run. -/
@[expose]
def paths :
    ℕ → List (ResidualArc Arc) :=
  fun n ↦ path (chosenPath n)

/-- The explicit stage flows and paths form an augmenting-path run from zero, with
feasible flows and a bottleneck update at each nonterminal stage. -/
@[expose]
def IsAugmentingPathsAlgorithm (u : ℕ) : Prop :=
  NetworkFlow.IsAugmentingPathsAlgorithm
    tail head s t (capacity u)
    (flows u) paths

/-- Stage `k` is terminal for the fixed run when the truncated flow family has no
residual `s,t`-path there. -/
@[expose]
def StopsAt (u k : ℕ) : Prop :=
  NetworkFlow.AugmentingPathsAlgorithm.StopsAt
    tail head s t (capacity u)
    (flows u) k

/-- The run is longest-simple when every chosen nonterminal residual path is
longest among the simple residual `s,t`-paths. -/
@[expose]
def IsLongestSimpleRun (u : ℕ) : Prop :=
  ∀ n, ¬ StopsAt u n →
    IsLongestSimpleResidualSTPath
      tail head (capacity u)
      (flows u n) s t (paths n)

/-- The explicit flow formula starts from the zero flow. -/
lemma flowAfter_zero :
    flowAfter 0 = 0 := by
  -- At stage `0`, both the quotient and remainder in the closed form vanish.
  funext a
  cases a <;> simp [flowAfter]

/-- After an even number of alternating augmentations, the four outer
forward arcs each carry `q`, while the middle forward arc carries `0`. -/
lemma flowAfter_even (q : ℕ) :
    flowAfter (2 * q) =
      fun a ↦ match a with
        | .sv => q
        | .sw => q
        | .vw => 0
        | .vt => q
        | .wt => q := by
  -- The parity data of `2q` are `q = (2q)/2` and `0 = (2q)%2`.
  funext a
  cases a <;> simp [flowAfter]

/-- After an odd number of alternating augmentations, the middle
forward arc carries `1`, and exactly one extra unit has been sent along the upper-left and
lower-right outer arcs. -/
lemma flowAfter_odd (q : ℕ) :
    flowAfter (2 * q + 1) =
      fun a ↦ match a with
        | .sv => q + 1
        | .sw => q
        | .vw => 1
        | .vt => q
        | .wt => q + 1 := by
  -- The parity data of `2q + 1` are `q = (2q + 1)/2` and `1 = (2q + 1)%2`.
  have hdiv : (2 * q + 1) / 2 = q := by
    omega
  have hmod : (2 * q + 1) % 2 = 1 := by
    omega
  funext a
  cases a <;> simp [flowAfter, hdiv, hmod]

/-- The source fiber of outgoing arcs consists exactly of `sv` and
`sw`. -/
private lemma outgoingArcs_source :
    outgoingArcs tail s = {sv, sw} := by
  ext a
  cases a <;> simp [mem_outgoingArcs_iff, tail]

/-- No original arc enters the source vertex `s`. -/
private lemma incomingArcs_source :
    incomingArcs head s = ∅ := by
  ext a
  cases a <;> simp [mem_incomingArcs_iff, head]

/-- The only arc entering `v` is `sv`. -/
private lemma incomingArcs_v :
    incomingArcs head v = {sv} := by
  ext a
  cases a <;> simp [mem_incomingArcs_iff, head]

/-- The arcs leaving `v` are `vw` and `vt`. -/
private lemma outgoingArcs_v :
    outgoingArcs tail v = {vw, vt} := by
  ext a
  cases a <;> simp [mem_outgoingArcs_iff, tail]

/-- The arcs entering `w` are `sw` and `vw`. -/
private lemma incomingArcs_w :
    incomingArcs head w = {sw, vw} := by
  ext a
  cases a <;> simp [mem_incomingArcs_iff, head]

/-- The only arc leaving `w` is `wt`. -/
private lemma outgoingArcs_w :
    outgoingArcs tail w = {wt} := by
  ext a
  cases a <;> simp [mem_outgoingArcs_iff, tail]

/-- The explicit even and odd closed forms give the source-flow value
directly, because exactly the arcs `sv` and `sw` leave `s` and no arc enters `s`. -/
private lemma sourceValue_parity
    (q : ℕ) :
    stFlowValue tail head s (flowAfter (2 * q)) =
        ((2 * q : ℕ) : ℝ) ∧
      stFlowValue tail head s
          (flowAfter (2 * q + 1)) =
        ((2 * q + 1 : ℕ) : ℝ) := by
  constructor
  · -- Rewrite the source value through the explicit outgoing and incoming source fibers.
    rw [stFlowValue, outgoing_def, incoming_def]
    rw [outgoingArcs_source, incomingArcs_source]
    rw [flowAfter_even]
    -- The source has outgoing arcs `sv, sw` and no incoming arcs in the fixed network.
    rw [Finset.sum_pair (by decide : (sv : Arc) ≠ sw)]
    simp only [Finset.sum_empty, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · -- The odd-stage formula changes only the `sv` contribution by one extra unit.
    rw [stFlowValue, outgoing_def, incoming_def]
    rw [outgoingArcs_source, incomingArcs_source]
    rw [flowAfter_odd]
    -- The same source-fiber computation now yields `q + (q + 1) = 2q + 1`.
    rw [Finset.sum_pair (by decide : (sv : Arc) ≠ sw)]
    simp only [Finset.sum_empty, sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- The explicit stage counter matches the value of the stage-`k`
flow, because each augmentation increases the source outflow by exactly one unit. -/
lemma flowValue_eq_stage
    (u k : ℕ) :
    stFlowValue tail head s (flowAfter k) = k := by
  -- Route correction: compute the source value first in the even/odd normal forms, then dispatch
  -- on the parity decomposition of `k`.
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · -- The even branch is exactly the first half of the parity package.
    exact (sourceValue_parity q).1
  · -- The odd branch is exactly the second half of the parity package.
    exact (sourceValue_parity q).2

/-- The explicit even-stage closed form is a feasible flow whenever
`q ≤ u`. -/
private lemma flowAfter_even_feasible
    (u q : ℕ) (hq : q ≤ u) :
    IsFeasibleSTFlow
      tail head s t (capacity u)
      (flowAfter (2 * q)) := by
  have hqR : (q : ℝ) ≤ u := by
    exact_mod_cast hq
  refine
    { nonneg := ?_
      conservation := ?_
      le_capacity := ?_ }
  · -- The even-stage closed form is arcwise nonnegative by inspection.
    intro e
    cases e <;> simp [flowAfter_even]
  · -- Route correction: conservation is checked only at the internal vertices `v` and `w`.
    intro x hxS hxT
    cases x with
    | s =>
        exfalso
        exact hxS rfl
    | v =>
        change incoming head (flowAfter (2 * q)) v =
          outgoing tail (flowAfter (2 * q)) v
        rw [incoming_def, outgoing_def]
        rw [incomingArcs_v, outgoingArcs_v]
        rw [flowAfter_even]
        rw [Finset.sum_singleton, Finset.sum_pair (by decide : (vw : Arc) ≠ vt)]
        ring
    | w =>
        change incoming head (flowAfter (2 * q)) w =
          outgoing tail (flowAfter (2 * q)) w
        rw [incoming_def, outgoing_def]
        rw [incomingArcs_w, outgoingArcs_w]
        rw [flowAfter_even]
        rw [Finset.sum_pair (by decide : (sw : Arc) ≠ vw), Finset.sum_singleton]
        ring
    | t =>
        exfalso
        exact hxT rfl
  · -- The outer arcs carry `q` and the middle arc carries `0`, so only `q ≤ u` matters.
    intro e
    cases e <;> simp [capacity, flowAfter_even, hqR]

/-- The explicit odd-stage closed form is a feasible flow whenever
`q < u`. -/
private lemma flowAfter_odd_feasible
    (u q : ℕ) (hq : q < u) :
    IsFeasibleSTFlow
      tail head s t (capacity u)
      (flowAfter (2 * q + 1)) := by
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have hq1_le : q + 1 ≤ u := Nat.succ_le_of_lt hq
  have hqR : (q : ℝ) ≤ u := by
    exact_mod_cast hq_le
  have hq1R : ((q + 1 : ℕ) : ℝ) ≤ u := by
    exact_mod_cast hq1_le
  refine
    { nonneg := ?_
      conservation := ?_
      le_capacity := ?_ }
  · -- The odd-stage closed form is still arcwise nonnegative by inspection.
    intro e
    cases e with
    | sv =>
        simpa [flowAfter_odd] using show (0 : ℝ) ≤ q + 1 by positivity
    | sw =>
        simpa [flowAfter_odd]
    | vw =>
        norm_num [flowAfter_odd]
    | vt =>
        simpa [flowAfter_odd]
    | wt =>
        simpa [flowAfter_odd] using show (0 : ℝ) ≤ q + 1 by positivity
  · -- Route correction: the only conservation checks are still the internal vertices `v` and `w`.
    intro x hxS hxT
    cases x with
    | s =>
        exfalso
        exact hxS rfl
    | v =>
        change incoming head (flowAfter (2 * q + 1)) v =
          outgoing tail (flowAfter (2 * q + 1)) v
        rw [incoming_def, outgoing_def]
        rw [incomingArcs_v, outgoingArcs_v]
        rw [flowAfter_odd]
        rw [Finset.sum_singleton, Finset.sum_pair (by decide : (vw : Arc) ≠ vt)]
        ring
    | w =>
        change incoming head (flowAfter (2 * q + 1)) w =
          outgoing tail (flowAfter (2 * q + 1)) w
        rw [incoming_def, outgoing_def]
        rw [incomingArcs_w, outgoingArcs_w]
        rw [flowAfter_odd]
        rw [Finset.sum_pair (by decide : (sw : Arc) ≠ vw), Finset.sum_singleton]
    | t =>
        exfalso
        exact hxT rfl
  · -- The odd-stage flow uses the middle edge once and one extra unit on `sv` and `wt`.
    intro e
    cases e with
    | sv =>
        simpa [capacity, flowAfter_odd] using hq1R
    | sw =>
        simpa [capacity, flowAfter_odd] using hqR
    | vw =>
        norm_num [capacity, flowAfter_odd]
    | vt =>
        simpa [capacity, flowAfter_odd] using hqR
    | wt =>
        simpa [capacity, flowAfter_odd] using hq1R

/-- Every explicit stage of the alternating run is a feasible flow as long as it is used as a
stage of the augmenting-path algorithm. -/
lemma flowAfter_feasible
    (u k : ℕ) (hk : k ≤ 2 * u) :
    IsFeasibleSTFlow
      tail head s t (capacity u)
      (flowAfter k) := by
  -- Dispatch to the parity-specific feasible closed forms from the source-proof alternation.
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · -- The even branch only needs the stage bound `q ≤ u`.
    exact flowAfter_even_feasible u q (by omega)
  · -- The odd branch uses the strict inequality `q < u` extracted from `k ≤ 2u`.
    exact flowAfter_odd_feasible u q (by omega)

/-- The six relevant realized residual arcs have explicit capacities at
an even stage. -/
private lemma residualArcCapacity_even
    (u q : ℕ) (hq : q < u) :
    residual_arc_capacity (capacity u) (flowAfter (2 * q))
        ⟨.sv, .forward⟩ = u - q ∧
      residual_arc_capacity (capacity u) (flowAfter (2 * q))
          ⟨.sw, .forward⟩ = u - q ∧
        residual_arc_capacity (capacity u) (flowAfter (2 * q))
            ⟨.vw, .forward⟩ = 1 ∧
          residual_arc_capacity (capacity u) (flowAfter (2 * q))
              ⟨.vw, .backward⟩ = 0 ∧
            residual_arc_capacity (capacity u) (flowAfter (2 * q))
                ⟨.vt, .forward⟩ = u - q ∧
              residual_arc_capacity (capacity u) (flowAfter (2 * q))
                  ⟨.wt, .forward⟩ = u - q := by
  have hq_le : q ≤ u := Nat.le_of_lt hq
  -- Each relevant residual arc rewrites directly from the even-stage closed form.
  repeat' constructor <;>
    simp [residual_arc_capacity, capacity, flowAfter_even,
      Nat.cast_sub hq_le]

/-- The six relevant realized residual arcs have explicit capacities at
an odd stage. -/
private lemma residualArcCapacity_odd
    (u q : ℕ) (hq : q < u) :
    residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
        ⟨.sv, .forward⟩ = u - (q + 1) ∧
      residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
          ⟨.sw, .forward⟩ = u - q ∧
        residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
            ⟨.vw, .forward⟩ = 0 ∧
          residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
              ⟨.vw, .backward⟩ = 1 ∧
            residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
                ⟨.vt, .forward⟩ = u - q ∧
              residual_arc_capacity (capacity u) (flowAfter (2 * q + 1))
                  ⟨.wt, .forward⟩ = u - (q + 1) := by
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have hq1_le : q + 1 ≤ u := Nat.succ_le_of_lt hq
  -- Each relevant residual arc rewrites directly from the odd-stage closed form.
  repeat' constructor <;>
    simp [residual_arc_capacity, capacity, flowAfter_odd,
      Nat.cast_sub hq_le, Nat.cast_sub hq1_le]

/-- At an even stage `2q`, the two direct paths have residual capacity
`u - q`, the forward three-arc path `zig` has residual capacity `1`, and the reverse path `zag`
is blocked. -/
lemma pathResidualCapacity_even
    (u q : ℕ) (hq : q < u) :
    pathResidualCapacity u (flowAfter (2 * q)) =
      fun P ↦ match P with
        | .upper => u - q
        | .lower => u - q
        | .zig => 1
        | .zag => 0 := by
  rcases residualArcCapacity_even u q hq with
    ⟨hsv, hsw, hvwf, hvwb, hvt, hwt⟩
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have houter_nonneg : (0 : ℝ) ≤ (((u - q : ℕ) : ℝ)) := by
    positivity
  have hone_le_outer_nat : 1 ≤ u - q := by
    omega
  have hone_le_outer : (1 : ℝ) ≤ (((u - q : ℕ) : ℝ)) := by
    exact_mod_cast hone_le_outer_nat
  have houter_nonneg_real : (0 : ℝ) ≤ u - q := by
    simpa [Nat.cast_sub hq_le] using houter_nonneg
  have hone_le_outer_real : (1 : ℝ) ≤ u - q := by
    simpa [Nat.cast_sub hq_le] using hone_le_outer
  -- Reduce the four named path bottlenecks to the arc-level residual-capacity table.
  funext P
  cases P with
  | upper =>
      simp [pathResidualCapacity, hsv, hvt, Nat.cast_sub hq_le]
  | lower =>
      simp [pathResidualCapacity, hsw, hwt, Nat.cast_sub hq_le]
  | zig =>
      calc
        pathResidualCapacity u (flowAfter (2 * q)) .zig
            = min ((u : ℝ) - q) (min (1 : ℝ) ((u : ℝ) - q)) := by
                simp [pathResidualCapacity, hsv, hvwf, hwt]
        _ = min ((u : ℝ) - q) 1 := by rw [min_eq_left hone_le_outer_real]
        _ = 1 := by rw [min_eq_right hone_le_outer_real]
  | zag =>
      calc
        pathResidualCapacity u (flowAfter (2 * q)) .zag
            = min ((u : ℝ) - q) (min (0 : ℝ) ((u : ℝ) - q)) := by
                simp [pathResidualCapacity, hsw, hvwb, hvt]
        _ = min ((u : ℝ) - q) 0 := by rw [min_eq_left houter_nonneg_real]
        _ = 0 := by rw [min_eq_right houter_nonneg_real]

/-- At odd stages, the direct two-arc bottlenecks normalize to the
smaller outer residual capacity `u - (q + 1)`. -/
private lemma odd_direct_bottleneck_normalization
    (u q : ℕ) (hq : q < u) :
    min ((u : ℝ) - (q + 1)) ((u : ℝ) - q) = (((u - (q + 1) : ℕ) : ℝ)) ∧
      min ((u : ℝ) - q) ((u : ℝ) - (q + 1)) = (((u - (q + 1) : ℕ) : ℝ)) := by
  have hq1_le : q + 1 ≤ u := Nat.succ_le_of_lt hq
  have hstep :
      (u : ℝ) - (q + 1) ≤ (u : ℝ) - q := by
    linarith
  constructor
  · -- The `upper` path sees the smaller outer residual capacity first.
    calc
      min ((u : ℝ) - (q + 1)) ((u : ℝ) - q) = (u : ℝ) - (q + 1) := by
        rw [min_eq_left hstep]
      _ = (((u - (q + 1) : ℕ) : ℝ)) := by
        symm
        rw [Nat.cast_sub hq1_le]
        norm_num
  · -- The `lower` path sees the same two quantities in the opposite order.
    calc
      min ((u : ℝ) - q) ((u : ℝ) - (q + 1)) = (u : ℝ) - (q + 1) := by
        rw [min_eq_right hstep]
      _ = (((u - (q + 1) : ℕ) : ℝ)) := by
        symm
        rw [Nat.cast_sub hq1_le]
        norm_num

/-- At an odd stage `2q + 1`, the two direct paths have residual
capacity `u - (q + 1)`, the forward three-arc path `zig` is blocked, and the reverse three-arc
path `zag` has residual capacity `1`. -/
lemma pathResidualCapacity_odd
    (u q : ℕ) (hq : q < u) :
    pathResidualCapacity u (flowAfter (2 * q + 1)) =
      fun P ↦ match P with
        | .upper => u - (q + 1)
        | .lower => u - (q + 1)
        | .zig => 0
        | .zag => 1 := by
  rcases residualArcCapacity_odd u q hq with
    ⟨hsv, hsw, hvwf, hvwb, hvt, hwt⟩
  rcases odd_direct_bottleneck_normalization u q hq with ⟨hupper, hlower⟩
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have hq1_le : q + 1 ≤ u := Nat.succ_le_of_lt hq
  have hone_le_outer_nat : 1 ≤ u - q := by
    omega
  have hone_le_outer : (1 : ℝ) ≤ (((u - q : ℕ) : ℝ)) := by
    exact_mod_cast hone_le_outer_nat
  have hblocked_nonneg : (0 : ℝ) ≤ (((u - (q + 1) : ℕ) : ℝ)) := by
    positivity
  have hone_le_outer_real : (1 : ℝ) ≤ (u : ℝ) - q := by
    simpa [Nat.cast_sub hq_le] using hone_le_outer
  have hblocked_nonneg_real : (0 : ℝ) ≤ (u : ℝ) - (q + 1) := by
    simpa [Nat.cast_sub hq1_le] using hblocked_nonneg
  -- Reduce each named path to the odd-stage arc-capacity table and the direct-path
  -- normalization lemma.
  funext P
  cases P with
  | upper =>
      calc
        pathResidualCapacity u (flowAfter (2 * q + 1)) .upper
            = min ((u : ℝ) - (q + 1)) ((u : ℝ) - q) := by
                simp [pathResidualCapacity, hsv, hvt]
        _ = (((u - (q + 1) : ℕ) : ℝ)) := by simpa using hupper
        _ = (u : ℝ) - (q + 1) := by
              rw [Nat.cast_sub hq1_le]
              norm_num
  | lower =>
      calc
        pathResidualCapacity u (flowAfter (2 * q + 1)) .lower
            = min ((u : ℝ) - q) ((u : ℝ) - (q + 1)) := by
                simp [pathResidualCapacity, hsw, hwt]
        _ = (((u - (q + 1) : ℕ) : ℝ)) := by simpa using hlower
        _ = (u : ℝ) - (q + 1) := by
              rw [Nat.cast_sub hq1_le]
              norm_num
  | zig =>
      calc
        pathResidualCapacity u (flowAfter (2 * q + 1)) .zig
            = min ((u : ℝ) - (q + 1)) (min (0 : ℝ) ((u : ℝ) - (q + 1))) := by
                simp [pathResidualCapacity, hsv, hvwf, hwt]
        _ = min ((u : ℝ) - (q + 1)) 0 := by
              rw [min_eq_left hblocked_nonneg_real]
        _ = 0 := by
              rw [min_eq_right hblocked_nonneg_real]
  | zag =>
      calc
        pathResidualCapacity u (flowAfter (2 * q + 1)) .zag
            = min ((u : ℝ) - q) (min (1 : ℝ) ((u : ℝ) - q)) := by
                simp [pathResidualCapacity, hsw, hvwb, hvt]
        _ = min ((u : ℝ) - q) 1 := by
              rw [min_eq_left hone_le_outer_real]
        _ = 1 := by
              rw [min_eq_right hone_le_outer_real]

/-- The fixed network has no realized residual arc from `s` directly to
`t`, so a simple residual `s,t`-path cannot have length `1`. -/
private lemma no_singleton_simple_residual_st_path
    (u k : ℕ) (a : ResidualArc Arc) :
    ¬ IsSimpleResidualSTPath
      tail head (capacity u)
      (flowAfter k) s t [a] := by
  intro hP
  rcases hP with ⟨hPath, _⟩
  rcases hPath with ⟨_, _, hstart, hend, _⟩
  -- A singleton residual path from `s` to `t` would have to be a realized residual arc with
  -- endpoints `s → t`, but no orientation of the five original arcs has those endpoints.
  have htail : ResidualArc.tail tail head a = s := by
    simpa using hstart
  have hhead : ResidualArc.head tail head a = t := by
    simpa using hend
  rcases a with ⟨e, o⟩
  cases e <;> cases o <;>
    simp [ResidualArc.tail, ResidualArc.head, tail, head] at htail hhead

/-- For the six endpoint pairs that can appear in the source-faithful
path classification, the ordered endpoints determine the unique realized residual arc. -/
private lemma residual_arc_eq_of_admissible_endpoints
    {a : ResidualArc Arc} :
    ((ResidualArc.tail tail head a = s ∧
          ResidualArc.head tail head a = v) →
        a = ⟨.sv, .forward⟩) ∧
      ((ResidualArc.tail tail head a = s ∧
            ResidualArc.head tail head a = w) →
          a = ⟨.sw, .forward⟩) ∧
        ((ResidualArc.tail tail head a = v ∧
              ResidualArc.head tail head a = w) →
            a = ⟨.vw, .forward⟩) ∧
          ((ResidualArc.tail tail head a = w ∧
                ResidualArc.head tail head a = v) →
              a = ⟨.vw, .backward⟩) ∧
            ((ResidualArc.tail tail head a = v ∧
                  ResidualArc.head tail head a = t) →
                a = ⟨.vt, .forward⟩) ∧
              ((ResidualArc.tail tail head a = w ∧
                    ResidualArc.head tail head a = t) →
                  a = ⟨.wt, .forward⟩) := by
  -- Enumerating the five original arcs and two residual orientations leaves a unique witness for
  -- each admissible endpoint pair used by the source proof's four-path case split.
  rcases a with ⟨e, o⟩
  cases e <;> cases o <;>
    simp [ResidualArc.tail, ResidualArc.head, tail, head]

/-- In the fixed network, the ordered endpoints `s → v` determine the
unique realized residual arc `sv` in forward orientation. -/
private lemma residual_arc_eq_sv_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = s)
    (hhead : ResidualArc.head tail head a = v) :
    a = ⟨.sv, .forward⟩ := by
  -- Specialize the admissible-endpoint package to the `s → v` pair.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).1 ⟨htail, hhead⟩

/-- In the fixed network, the ordered endpoints `s → w` determine the
unique realized residual arc `sw` in forward orientation. -/
private lemma residual_arc_eq_sw_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = s)
    (hhead : ResidualArc.head tail head a = w) :
    a = ⟨.sw, .forward⟩ := by
  -- Specialize the admissible-endpoint package to the `s → w` pair.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).2.1 ⟨htail, hhead⟩

/-- In the fixed network, the ordered endpoints `v → w` determine the
unique forward realized residual arc on the middle edge. -/
private lemma residual_arc_eq_vw_forward_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = v)
    (hhead : ResidualArc.head tail head a = w) :
    a = ⟨.vw, .forward⟩ := by
  -- Specialize the admissible-endpoint package to the forward middle arc.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).2.2.1 ⟨htail, hhead⟩

/-- In the fixed network, the ordered endpoints `w → v` determine the
unique backward realized residual arc on the middle edge. -/
private lemma residual_arc_eq_vw_backward_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = w)
    (hhead : ResidualArc.head tail head a = v) :
    a = ⟨.vw, .backward⟩ := by
  -- Specialize the admissible-endpoint package to the backward middle arc.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).2.2.2.1 ⟨htail, hhead⟩

/-- In the fixed network, the ordered endpoints `v → t` determine the
unique realized residual arc `vt` in forward orientation. -/
private lemma residual_arc_eq_vt_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = v)
    (hhead : ResidualArc.head tail head a = t) :
    a = ⟨.vt, .forward⟩ := by
  -- Specialize the admissible-endpoint package to the `v → t` pair.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).2.2.2.2.1 ⟨htail, hhead⟩

/-- In the fixed network, the ordered endpoints `w → t` determine the
unique realized residual arc `wt` in forward orientation. -/
private lemma residual_arc_eq_wt_of_tail_head
    {a : ResidualArc Arc}
    (htail : ResidualArc.tail tail head a = w)
    (hhead : ResidualArc.head tail head a = t) :
    a = ⟨.wt, .forward⟩ := by
  -- Specialize the admissible-endpoint package to the `w → t` pair.
  exact (residual_arc_eq_of_admissible_endpoints (a := a)).2.2.2.2.2 ⟨htail, hhead⟩

/-- Every simple residual `s,t`-path in the fixed four-vertex network
has exactly two or three realized residual arcs. -/
private lemma simple_residual_path_length_eq_two_or_three
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P) :
    P.length = 2 ∨ P.length = 3 := by
  have hnonempty : P ≠ [] := hP.1.1
  have hverts_len :
      (residualPathVertices tail head P).length = P.length + 1 :=
    residualPathVertices_length_eq_add_one tail head hnonempty
  have hverts_bound :
      (residualPathVertices tail head P).length ≤
        Fintype.card Vertex :=
    List.Nodup.length_le_card hP.2
  have hupper : P.length ≤ 3 := by
    have hcard : Fintype.card Vertex = 4 := by rfl
    omega
  have hnot_one : P.length ≠ 1 := by
    intro hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
    exact no_singleton_simple_residual_st_path u k a hP
  have hpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hnonempty
  omega

/-- A simple residual `s,t`-path of length `2` must visit either the
upper vertex sequence `s-v-t` or the lower one `s-w-t`. -/
private lemma simple_residual_vertices_of_length_two
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P)
    (hlen : P.length = 2) :
    residualPathVertices tail head P = [s, v, t] ∨
      residualPathVertices tail head P = [s, w, t] := by
  rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
  rcases hP with ⟨⟨_, _, hstart, hend, _⟩, hnodup⟩
  have htail_a :
      ResidualArc.tail tail head a = s := by
    simpa using hstart
  have hhead_b :
      ResidualArc.head tail head b = t := by
    simpa using hend
  -- The middle visited vertex cannot be `s` or `t`, so only `v` and `w` remain.
  cases hmid : ResidualArc.head tail head a with
  | s =>
      exfalso
      simpa [residualPathVertices, htail_a, hhead_b, hmid] using hnodup
  | v =>
      left
      simp [residualPathVertices, htail_a, hhead_b, hmid]
  | w =>
      right
      simp [residualPathVertices, htail_a, hhead_b, hmid]
  | t =>
      exfalso
      simpa [residualPathVertices, htail_a, hhead_b, hmid] using hnodup

/-- A simple residual `s,t`-path of length `3` must visit one of the
two alternating vertex sequences `s-v-w-t` or `s-w-v-t`. -/
private lemma simple_residual_vertices_of_length_three
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P)
    (hlen : P.length = 3) :
    residualPathVertices tail head P = [s, v, w, t] ∨
      residualPathVertices tail head P = [s, w, v, t] := by
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  rcases hP with ⟨⟨_, _, hstart, hend, _⟩, hnodup⟩
  have htail_a :
      ResidualArc.tail tail head a = s := by
    simpa using hstart
  have hhead_c :
      ResidualArc.head tail head c = t := by
    simpa using hend
  let x := ResidualArc.head tail head a
  let y := ResidualArc.head tail head b
  have hverts_nodup : ([s, x, y, t] : List Vertex).Nodup := by
    simpa [x, y, residualPathVertices, htail_a, hhead_c] using hnodup
  have hxy : (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
    simp at hverts_nodup
    have hx_ne_s : x ≠ s := by
      simpa [eq_comm] using hverts_nodup.1.1
    have hy_ne_s : y ≠ s := by
      simpa [eq_comm] using hverts_nodup.1.2
    have hxy_ne : x ≠ y := by
      exact hverts_nodup.2.1.1
    have hx_ne_t : x ≠ t := by
      simpa [eq_comm] using hverts_nodup.2.1.2
    have hy_ne_t : y ≠ t := by
      simpa [eq_comm] using hverts_nodup.2.2
    have hx_cases : x = v ∨ x = w := by
      cases hx : x with
      | s => exact False.elim (hx_ne_s hx)
      | v => exact Or.inl rfl
      | w => exact Or.inr rfl
      | t => exact False.elim (hx_ne_t hx)
    have hy_cases : y = v ∨ y = w := by
      cases hy : y with
      | s => exact False.elim (hy_ne_s hy)
      | v => exact Or.inl rfl
      | w => exact Or.inr rfl
      | t => exact False.elim (hy_ne_t hy)
    -- With only `v` and `w` available and `x ≠ y`, the pair is forced.
    rcases hx_cases with hx | hx
    · rcases hy_cases with hy | hy
      · exfalso
        exact hxy_ne (hx.trans hy.symm)
      · exact Or.inl ⟨hx, hy⟩
    · rcases hy_cases with hy | hy
      · exact Or.inr ⟨hx, hy⟩
      · exfalso
        exact hxy_ne (hx.trans hy.symm)
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    simp [x, y, residualPathVertices, htail_a, hhead_c, hx, hy]
  · right
    simp [x, y, residualPathVertices, htail_a, hhead_c, hx, hy]

/-- A simple residual `s,t`-path of length `2` realizes exactly one of
the two direct residual paths. -/
private lemma simple_residual_path_of_length_two_cases
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P)
    (hlen : P.length = 2) :
    P = path .upper ∨ P = path .lower := by
  rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
  rcases hP with ⟨⟨hne, hactive, hstart, hend, hchain⟩, hnodup⟩
  have htail_a :
      ResidualArc.tail tail head a = s := by
    simpa using hstart
  have hhead_b :
      ResidualArc.head tail head b = t := by
    simpa using hend
  have hab :
      ResidualArc.head tail head a =
        ResidualArc.tail tail head b := by
    simpa using hchain
  have hP' :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t [a, b] :=
    ⟨⟨hne, hactive, hstart, hend, hchain⟩, hnodup⟩
  -- Reconstruct the realized residual arcs from the classified middle vertex.
  rcases simple_residual_vertices_of_length_two u k hP' (by simp) with hverts | hverts
  · left
    have hhead_a :
        ResidualArc.head tail head a = v := by
      simpa [residualPathVertices, htail_a, hhead_b] using hverts
    have htail_b :
        ResidualArc.tail tail head b = v := by
      simpa [hhead_a] using hab.symm
    have ha_eq : a = ⟨.sv, .forward⟩ := residual_arc_eq_sv_of_tail_head htail_a hhead_a
    have hb_eq : b = ⟨.vt, .forward⟩ := residual_arc_eq_vt_of_tail_head htail_b hhead_b
    simpa [path, ha_eq, hb_eq]
  · right
    have hhead_a :
        ResidualArc.head tail head a = w := by
      simpa [residualPathVertices, htail_a, hhead_b] using hverts
    have htail_b :
        ResidualArc.tail tail head b = w := by
      simpa [hhead_a] using hab.symm
    have ha_eq : a = ⟨.sw, .forward⟩ := residual_arc_eq_sw_of_tail_head htail_a hhead_a
    have hb_eq : b = ⟨.wt, .forward⟩ := residual_arc_eq_wt_of_tail_head htail_b hhead_b
    simpa [path, ha_eq, hb_eq]

/-- A simple residual `s,t`-path of length `3` realizes exactly one of
the two alternating residual paths. -/
private lemma simple_residual_path_of_length_three_cases
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P)
    (hlen : P.length = 3) :
    P = path .zig ∨ P = path .zag := by
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  rcases hP with ⟨⟨hne, hactive, hstart, hend, hchain⟩, hnodup⟩
  have htail_a :
      ResidualArc.tail tail head a = s := by
    simpa using hstart
  have hhead_c :
      ResidualArc.head tail head c = t := by
    simpa using hend
  have hab_hbc :
      ResidualArc.head tail head a =
          ResidualArc.tail tail head b ∧
        ResidualArc.head tail head b =
          ResidualArc.tail tail head c := by
    simpa using hchain
  have hP' :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t [a, b, c] :=
    ⟨⟨hne, hactive, hstart, hend, hchain⟩, hnodup⟩
  -- Reconstruct the realized residual arcs from the classified pair of internal vertices.
  rcases simple_residual_vertices_of_length_three u k hP' (by simp) with hverts | hverts
  · left
    have hheads :
        ResidualArc.head tail head a = v ∧
          ResidualArc.head tail head b = w := by
      simpa [residualPathVertices, htail_a, hhead_c] using hverts
    have htail_b :
        ResidualArc.tail tail head b = v := by
      simpa [hheads.1] using hab_hbc.1.symm
    have htail_c :
        ResidualArc.tail tail head c = w := by
      simpa [hheads.2] using hab_hbc.2.symm
    have ha_eq : a = ⟨.sv, .forward⟩ := residual_arc_eq_sv_of_tail_head htail_a hheads.1
    have hb_eq : b = ⟨.vw, .forward⟩ :=
      residual_arc_eq_vw_forward_of_tail_head htail_b hheads.2
    have hc_eq : c = ⟨.wt, .forward⟩ := residual_arc_eq_wt_of_tail_head htail_c hhead_c
    simpa [path, ha_eq, hb_eq, hc_eq]
  · right
    have hheads :
        ResidualArc.head tail head a = w ∧
          ResidualArc.head tail head b = v := by
      simpa [residualPathVertices, htail_a, hhead_c] using hverts
    have htail_b :
        ResidualArc.tail tail head b = w := by
      simpa [hheads.1] using hab_hbc.1.symm
    have htail_c :
        ResidualArc.tail tail head c = v := by
      simpa [hheads.2] using hab_hbc.2.symm
    have ha_eq : a = ⟨.sw, .forward⟩ := residual_arc_eq_sw_of_tail_head htail_a hheads.1
    have hb_eq : b = ⟨.vw, .backward⟩ :=
      residual_arc_eq_vw_backward_of_tail_head htail_b hheads.2
    have hc_eq : c = ⟨.vt, .forward⟩ := residual_arc_eq_vt_of_tail_head htail_c hhead_c
    simpa [path, ha_eq, hb_eq, hc_eq]

/-- A simple residual `s,t`-path in the fixed four-vertex network can
visit only the vertex sequences `s-v-t`, `s-w-t`, `s-v-w-t`, or `s-w-v-t`. -/
lemma simpleResidualVertexSequence_cases
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P) :
    residualPathVertices tail head P = [s, v, t] ∨
      residualPathVertices tail head P = [s, w, t] ∨
      residualPathVertices tail head P = [s, v, w, t] ∨
      residualPathVertices tail head P = [s, w, v, t] := by
  -- Route correction: dispatch through the exact length-`2` and length-`3` structural lemmas
  -- instead of mixing vertex classification with residual-arc reconstruction.
  rcases simple_residual_path_length_eq_two_or_three u k hP with hlen | hlen
  · rcases simple_residual_vertices_of_length_two u k hP hlen with hverts | hverts
    · exact Or.inl hverts
    · exact Or.inr <| Or.inl hverts
  · rcases simple_residual_vertices_of_length_three u k hP hlen with hverts | hverts
    · exact Or.inr <| Or.inr <| Or.inl hverts
    · exact Or.inr <| Or.inr <| Or.inr hverts

/-- Every simple residual `s,t`-path at a stage of the four-vertex network is one of the four
named oriented paths. -/
lemma simpleResidualSTPath_cases
    (u k : ℕ) {P : List (ResidualArc Arc)}
    (hP :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter k) s t P) :
    P = path .upper ∨
      P = path .lower ∨
      P = path .zig ∨
      P = path .zag := by
  -- Dispatch on the path length first, then use the length-specific reconstruction adapters.
  rcases simple_residual_path_length_eq_two_or_three u k hP with hlen | hlen
  · rcases simple_residual_path_of_length_two_cases u k hP hlen with hcase | hcase
    · exact Or.inl hcase
    · exact Or.inr <| Or.inl hcase
  · rcases simple_residual_path_of_length_three_cases u k hP hlen with hcase | hcase
    · exact Or.inr <| Or.inr <| Or.inl hcase
    · exact Or.inr <| Or.inr <| Or.inr hcase

/-- At an even stage, the chosen path is a longest residual `s,t`-path
among all simple residual `s,t`-paths, and augmenting along it produces the next explicit
odd-stage flow. -/
private lemma zig_step_at_even_stage
    (u q : ℕ) (hq : q < u) :
    StepSpec u (2 * q) := by
  have hchosen : chosenPath (2 * q) = .zig := by
    simp [chosenPath]
  have htable := residualArcCapacity_even u q hq
  rcases htable with ⟨hsv, _, hvwf, _, _, hwt⟩
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have houter_pos : (0 : ℝ) < u - q := by
    have houter_pos_nat : (0 : ℝ) < ((u - q : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < u - q by omega)
    simpa [Nat.cast_sub hq_le] using houter_pos_nat
  have houter_ge_one : (1 : ℝ) ≤ u - q := by
    have houter_ge_one_nat : (1 : ℝ) ≤ ((u - q : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ u - q by omega)
    simpa [Nat.cast_sub hq_le] using houter_ge_one_nat
  have hεzig :
      pathResidualCapacity u (flowAfter (2 * q)) .zig = 1 := by
    simpa using congrArg (fun f ↦ f .zig) (pathResidualCapacity_even u q hq)
  have hzig_path :
      IsResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q)) s t (path .zig) := by
    refine ⟨by simp [path], ?_, ?_, ?_, ?_⟩
    · -- Every arc on `zig` is active by the even-stage residual-capacity table.
      intro a ha
      simp [path] at ha
      rcases ha with rfl | rfl | rfl
      · simpa [IsActiveResidualArc, hsv] using houter_pos
      · simpa [IsActiveResidualArc, hvwf]
      · simpa [IsActiveResidualArc, hwt] using houter_pos
    · -- The first realized residual arc starts at `s`.
      simp [path, ResidualArc.tail, tail, head]
    · -- The last realized residual arc ends at `t`.
      simp [path, ResidualArc.head, tail, head]
    · -- The explicit list already records the textbook `s-v-w-t` chain.
      simp [path, ResidualArc.tail, ResidualArc.head,
        tail, head]
  have hzig_simple :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q)) s t (path .zig) := by
    refine ⟨hzig_path, ?_⟩
    -- The vertex sequence of `zig` is `[s, v, w, t]`, hence simple.
    simp [path, residualPathVertices, ResidualArc.tail, ResidualArc.head,
      tail, head]
  have hbottleneck :
      NetworkFlow.IsBottleneckAugmentation
        tail head s t (capacity u)
        (flowAfter (2 * q)) (path .zig) 1 := by
    refine ⟨hzig_path, ?_, ?_⟩
    · -- The three residual capacities on `zig` are all at least the bottleneck value `1`.
      intro a ha
      simp [path] at ha
      rcases ha with rfl | rfl | rfl
      · simpa [hsv] using houter_ge_one
      · simpa [hvwf]
      · simpa [hwt] using houter_ge_one
    · -- The middle arc `vw` attains the bottleneck value exactly.
      refine ⟨⟨.vw, .forward⟩, by simp [path], ?_⟩
      simpa [hvwf]
  have hlongest :
      IsLongestSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q)) s t (path .zig) := by
    refine ⟨hzig_simple, ?_⟩
    intro Q hQ
    -- Each of the four named paths has at most three arcs.
    rcases simpleResidualSTPath_cases u (2 * q) hQ with
      rfl | rfl | rfl | rfl <;>
      simp [path]
  have haugment :
      augment_flow (flowAfter (2 * q)) 1 (path .zig) =
        flowAfter (2 * q + 1) := by
    funext e
    -- Augmenting along `zig` adds one unit exactly on `sv`, `vw`, and `wt`.
    cases e <;>
      simp [augment_flow, path, residual_forward_use_count,
        residual_backward_use_count, flowAfter_even,
        flowAfter_odd]
  -- Assemble the step specification from feasibility, bottleneck data, longestness, and the
  -- explicit augmentation formula.
  simp only [StepSpec, hchosen, hεzig]
  exact ⟨flowAfter_even_feasible u q (Nat.le_of_lt hq), hbottleneck, hlongest, haugment⟩

/-- At an odd stage, the chosen path is a longest residual `s,t`-path
among all simple residual `s,t`-paths, and augmenting along it produces the next explicit
even-stage flow. -/
private lemma zag_step_at_odd_stage
    (u q : ℕ) (hq : q < u) :
    StepSpec u (2 * q + 1) := by
  have hchosen : chosenPath (2 * q + 1) = .zag := by
    simp [chosenPath]
  have htable := residualArcCapacity_odd u q hq
  rcases htable with ⟨_, hsw, _, hvwb, hvt, _⟩
  have hq_le : q ≤ u := Nat.le_of_lt hq
  have houter_pos : (0 : ℝ) < u - q := by
    have houter_pos_nat : (0 : ℝ) < ((u - q : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < u - q by omega)
    simpa [Nat.cast_sub hq_le] using houter_pos_nat
  have houter_ge_one : (1 : ℝ) ≤ u - q := by
    have houter_ge_one_nat : (1 : ℝ) ≤ ((u - q : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ u - q by omega)
    simpa [Nat.cast_sub hq_le] using houter_ge_one_nat
  have hεzag :
      pathResidualCapacity u (flowAfter (2 * q + 1)) .zag = 1 := by
    simpa using congrArg (fun f ↦ f .zag) (pathResidualCapacity_odd u q hq)
  have hzag_path :
      IsResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q + 1)) s t (path .zag) := by
    refine ⟨by simp [path], ?_, ?_, ?_, ?_⟩
    · -- Every arc on `zag` is active by the odd-stage residual-capacity table.
      intro a ha
      simp [path] at ha
      rcases ha with rfl | rfl | rfl
      · simpa [IsActiveResidualArc, hsw] using houter_pos
      · simpa [IsActiveResidualArc, hvwb]
      · simpa [IsActiveResidualArc, hvt] using houter_pos
    · -- The first realized residual arc starts at `s`.
      simp [path, ResidualArc.tail, tail, head]
    · -- The last realized residual arc ends at `t`.
      simp [path, ResidualArc.head, tail, head]
    · -- The explicit list already records the textbook `s-w-v-t` chain.
      simp [path, ResidualArc.tail, ResidualArc.head,
        tail, head]
  have hzag_simple :
      IsSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q + 1)) s t (path .zag) := by
    refine ⟨hzag_path, ?_⟩
    -- The vertex sequence of `zag` is `[s, w, v, t]`, hence simple.
    simp [path, residualPathVertices, ResidualArc.tail, ResidualArc.head,
      tail, head]
  have hbottleneck :
      NetworkFlow.IsBottleneckAugmentation
        tail head s t (capacity u)
        (flowAfter (2 * q + 1)) (path .zag) 1 := by
    refine ⟨hzag_path, ?_, ?_⟩
    · -- The three residual capacities on `zag` are all at least the bottleneck value `1`.
      intro a ha
      simp [path] at ha
      rcases ha with rfl | rfl | rfl
      · simpa [hsw] using houter_ge_one
      · simpa [hvwb]
      · simpa [hvt] using houter_ge_one
    · -- The backward middle residual arc attains the bottleneck value exactly.
      refine ⟨⟨.vw, .backward⟩, by simp [path], ?_⟩
      simpa [hvwb]
  have hlongest :
      IsLongestSimpleResidualSTPath
        tail head (capacity u)
        (flowAfter (2 * q + 1)) s t (path .zag) := by
    refine ⟨hzag_simple, ?_⟩
    intro Q hQ
    -- Each of the four named paths has at most three arcs.
    rcases simpleResidualSTPath_cases u (2 * q + 1) hQ with
      rfl | rfl | rfl | rfl <;>
      simp [path]
  have haugment :
      augment_flow (flowAfter (2 * q + 1)) 1 (path .zag) =
        flowAfter (2 * q + 1 + 1) := by
    have hnext : 2 * q + 1 + 1 = 2 * (q + 1) := by
      omega
    rw [hnext]
    funext e
    -- Augmenting along `zag` adds one unit on `sw` and `vt`, and removes one on the middle edge.
    cases e <;>
      simp [augment_flow, path, residual_forward_use_count,
        residual_backward_use_count, flowAfter_even,
        flowAfter_odd]
  -- Assemble the step specification from feasibility, bottleneck data, longestness, and the
  -- explicit augmentation formula.
  simp only [StepSpec, hchosen, hεzag]
  exact ⟨flowAfter_odd_feasible u q hq, hbottleneck, hlongest, haugment⟩

/-- At every stage `k < 2u`, the flow is feasible and augmenting along the chosen longest simple
residual path by its bottleneck gives the next explicit flow. -/
lemma stepSpec_of_lt
    (u k : ℕ) (hk : k < 2 * u) :
    StepSpec u k := by
  -- The explicit run alternates by parity, so the even and odd step lemmas close the two cases.
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · exact zig_step_at_even_stage u q (by omega)
  · exact zag_step_at_odd_stage u q (by omega)

/-- The singleton cut `{s}` has capacity `2u` in the fixed network. -/
private lemma singleton_source_cut_capacity
    (u : ℕ) :
    cutCapacity tail head (capacity u)
      ({s} : Set Vertex) =
        2 * u := by
  have hcut_arcs :
      outgoingCutArcs tail head
          ({s} : Set Vertex) = {sv, sw} := by
    ext a
    cases a <;>
      simp [mem_outgoingCutArcs_iff, tail, head]
  -- Only the two arcs leaving `s` cross the singleton cut.
  rw [cutCapacity, hcut_arcs, Finset.sum_pair (by decide : (sv : Arc) ≠ sw)]
  simp [capacity]
  ring

/-- Once the alternating run reaches stage `2u`, the residual network
has no directed `s,t`-path. -/
lemma noResidualSTPath_at_terminal_stage
    (u : ℕ) :
    NoResidualSTPath
      tail head (capacity u)
      (flowAfter (2 * u)) s t := by
  let S : Set Vertex := {s}
  have hx :
      IsFeasibleSTFlow
        tail head s t (capacity u)
        (flowAfter (2 * u)) :=
    flowAfter_even_feasible u u le_rfl
  have hS : IsSTCutSide s t S := by
    -- The singleton source side is an `s,t`-cut because it contains `s` and excludes `t`.
    simpa [S, IsSTCutSide]
  have hvalue :
      stFlowValue tail head s
          (flowAfter (2 * u)) = 2 * u := by
    simpa using flowValue_eq_stage u (2 * u)
  have hcut :
      cutCapacity tail head (capacity u) S =
        2 * u := by
    simpa [S] using singleton_source_cut_capacity u
  have hmax :
      IsMaximumSTFlow
        tail head s t (capacity u)
        (flowAfter (2 * u)) := by
    -- Matching the singleton-cut capacity to the terminal flow value closes the max-flow/min-cut
    -- argument in the source route.
    refine isMaximumSTFlow_of_stFlowValue_eq_cutCapacity
      tail head (capacity u)
      (flowAfter (2 * u)) s t S hx hS ?_
    calc
      stFlowValue tail head s
          (flowAfter (2 * u))
          = 2 * u := hvalue
      _ = cutCapacity tail head (capacity u) S := by
        symm
        exact hcut
  exact
    (isMaximumSTFlow_iff_noResidualSTPath
      tail head (capacity u)
      (flowAfter (2 * u)) s t (by decide) hx).1 hmax

/-- The explicit stagewise data satisfy the augmenting-path algorithm
predicate. The explicit stage formula is used up to stage `2u`; afterwards the run stays at the
terminal feasible flow. -/
lemma isAugmentingPathsAlgorithm
    (u : ℕ) :
    IsAugmentingPathsAlgorithm u := by
  refine
    { start_eq_zero := ?_
      feasible := ?_
      step := ?_ }
  · simpa [flows] using flowAfter_zero
  · intro n
    simpa [flows] using
      flowAfter_feasible u (min n (2 * u)) (Nat.min_le_right _ _)
  · intro n hn
    by_cases hnu : n < 2 * u
    · have hstep := stepSpec_of_lt u n hnu
      refine ⟨pathResidualCapacity u (flowAfter n)
        (chosenPath n), ?_, ?_⟩
      · simpa [flows, paths, Nat.min_eq_left (Nat.le_of_lt hnu)] using
          hstep.2.1
      · have hn1 : min (n + 1) (2 * u) = n + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hnu)
        simpa [flows, paths,
          Nat.min_eq_left (Nat.le_of_lt hnu), hn1] using hstep.2.2.2.symm
    · have hterminal :
          StopsAt u n := by
        simpa [StopsAt, NetworkFlow.AugmentingPathsAlgorithm.StopsAt, flows,
          Nat.min_eq_right (Nat.le_of_not_lt hnu)] using
          noResidualSTPath_at_terminal_stage u
      exact False.elim (hn hterminal)

/-- Before stage `2u`, the explicit augmenting-path run has not yet terminated. -/
lemma not_stopsAt_of_lt
    (u k : ℕ) (hk : k < 2 * u) :
    ¬ StopsAt u k := by
  intro hstop
  have halg := isAugmentingPathsAlgorithm u
  have hmax :
      IsMaximumSTFlow
        tail head s t (capacity u)
        (flows u k) :=
    NetworkFlow.IsAugmentingPathsAlgorithm.isMaximumSTFlow_of_stopsAt
      tail head s t (capacity u)
      (flows u) paths halg hstop (by decide)
  have hcompare :
      stFlowValue tail head s (flows u (2 * u)) ≤
        stFlowValue tail head s (flows u k) :=
    hmax.le_st_flow_value (flows u (2 * u)) (halg.feasible (2 * u))
  have hk_value :
      stFlowValue tail head s (flows u k) = k := by
    -- Before the terminal stage, the truncated flow family agrees with the explicit stage flow.
    simpa [flows, Nat.min_eq_left (Nat.le_of_lt hk)] using
      flowValue_eq_stage u k
  have hterminal_value :
      stFlowValue tail head s (flows u (2 * u)) =
        2 * u := by
    simpa [flows] using flowValue_eq_stage u (2 * u)
  have hkR : (k : ℝ) < 2 * u := by
    exact_mod_cast hk
  have hcompareR : (2 * u : ℝ) ≤ k := by
    simpa [hk_value, hterminal_value] using hcompare
  linarith

/-- The explicit run chooses a longest simple residual `s,t`-path at every
nonterminal stage. -/
theorem isLongestSimpleRun
    (u : ℕ) :
    IsLongestSimpleRun u := by
  intro n hn
  by_cases hnu : n < 2 * u
  · have hstep := stepSpec_of_lt u n hnu
    simpa [IsLongestSimpleRun, flows, paths,
      Nat.min_eq_left (Nat.le_of_lt hnu)] using hstep.2.2.1
  · exfalso
    exact hn <| by
      simpa [StopsAt, NetworkFlow.AugmentingPathsAlgorithm.StopsAt, flows,
        Nat.min_eq_right (Nat.le_of_not_lt hnu)] using
        noResidualSTPath_at_terminal_stage u

/-- The alternating three-arc paths form a longest-augmenting-path run on the four-vertex
network. At each nonterminal stage the chosen path is longest among simple residual
`s,t`-paths, and the flow at stage `2u` is terminal. -/
theorem alternating_run
    (u : ℕ) :
    IsAugmentingPathsAlgorithm u ∧
      IsLongestSimpleRun u ∧
      StopsAt u (2 * u) := by
  refine ⟨isAugmentingPathsAlgorithm u, isLongestSimpleRun u, ?_⟩
  simpa [StopsAt, NetworkFlow.AugmentingPathsAlgorithm.StopsAt, flows] using
    noResidualSTPath_at_terminal_stage u

/-- With outer capacities `u` and middle capacity `1`, the alternating longest-simple
augmenting-path run first stops after exactly `2u` augmentations. -/
theorem run_has_exactly_two_mul_iterations
    (u : ℕ) :
    IsAugmentingPathsAlgorithm u ∧
      IsLongestSimpleRun u ∧
      (∀ k < 2 * u, ¬ StopsAt u k) ∧
      StopsAt u (2 * u) := by
  refine
    ⟨isAugmentingPathsAlgorithm u, isLongestSimpleRun u, ?_, ?_⟩
  · intro k hk
    exact not_stopsAt_of_lt u k hk
  · simpa [StopsAt, NetworkFlow.AugmentingPathsAlgorithm.StopsAt, flows] using
      noResidualSTPath_at_terminal_stage u

/-- For positive `u`, the `2u` augmentations dominate `2^(inputSize u - 1)`, an exponential
lower bound in the binary encoding length of the varying capacity. -/
theorem iterations_exponential
    (u : ℕ) (hu : 0 < u) :
    2 ^ (inputSize u - 1) ≤ 2 * u := by
  -- The varying input size is `log2 u + 1`, so the lower bound reduces to `2^(log2 u) ≤ u ≤ 2u`.
  rw [inputSize, Nat.add_sub_cancel]
  rw [Nat.log2_eq_log_two]
  exact (Nat.pow_log_le_self 2 hu.ne').trans (by omega)

end NetworkFlow.LongestAugmentingPath
