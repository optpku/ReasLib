/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.ShortestAugmentingPath
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The augmenting-path algorithm

An augmenting-path run starts at the zero flow and augments along a residual source-to-sink
path by its bottleneck amount at each nonterminal stage. At termination the flow is maximum,
and the vertices reachable from the source in the residual digraph determine a minimum cut.

A common denominator for the positive capacities makes each augmentation increase the flow
value by at least its reciprocal, which forces termination. Integral capacities yield an
integral maximum flow.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.3.3.
-/

public section

open scoped BigOperators

namespace NetworkFlow

variable {V A : Type} [Fintype A] [DecidableEq A]

namespace AugmentingPathsAlgorithm

/-- An augmenting-paths run stops at stage `k` when the current feasible flow has no residual
`s,t`-path in the residual digraph. -/
abbrev StopsAt
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (k : ℕ) : Prop :=
  NoResidualSTPath tail head c (flows k) s t

end AugmentingPathsAlgorithm

/-- A stage-indexed family of feasible `s,t`-flows follows the augmenting-paths algorithm when it
starts at the zero flow and each nonterminal stage augments the current flow along a residual
`s,t`-path by a bottleneck amount. -/
@[mk_iff isAugmentingPathsAlgorithm_iff]
class IsAugmentingPathsAlgorithm
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A)) : Prop where
  /-- The run starts from the zero flow. -/
  start_eq_zero : flows 0 = 0
  /-- Each stage is a feasible flow. -/
  feasible (n : ℕ) : IsFeasibleSTFlow tail head s t c (flows n)
  /-- A nonterminal stage augments by an attained bottleneck on its chosen path. -/
  step (n : ℕ)
      (hn : ¬ AugmentingPathsAlgorithm.StopsAt tail head s t c flows n) :
      ∃ ε, IsBottleneckAugmentation tail head s t c (flows n) (paths n) ε ∧
        flows (n + 1) = augment_flow (flows n) ε (paths n)

/-- This coercion value sends a run proof and a stage to the feasibility proof at that stage. -/
@[expose]
def IsAugmentingPathsAlgorithm.feasibleCoeFun
    {tail head : A → V} {s t : V} {c : A → ℝ}
    {flows : ℕ → A → ℝ} {paths : ℕ → List (ResidualArc A)} :
    CoeFun (IsAugmentingPathsAlgorithm tail head s t c flows paths)
      (fun _ ↦ (n : ℕ) → IsFeasibleSTFlow tail head s t c (flows n)) where
  coe hAlg := hAlg.feasible

namespace AugmentingPathsAlgorithm

/-- A shortest augmenting-path run is an augmenting-paths run in which every chosen nonterminal
residual path has minimum length. -/
class IsShortest
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A)) : Prop
    extends IsAugmentingPathsAlgorithm tail head s t c flows paths where
  /-- The designated path at each nonterminal stage has minimum length. -/
  shortest (n : ℕ) (hn : ¬ StopsAt tail head s t c flows n) :
    NetworkFlow.IsShortestResidualSTPath tail head c (flows n) s t (paths n)

/-- A nonterminal stage of a shortest run is a shortest augmenting-path step. -/
theorem IsShortest.isShortestAugmentingPathStep
    {tail head : A → V} {s t : V} {c : A → ℝ}
    {flows : ℕ → A → ℝ} {paths : ℕ → List (ResidualArc A)}
    (hshort : IsShortest tail head s t c flows paths) (n : ℕ)
    (hn : ¬ StopsAt tail head s t c flows n) :
    NetworkFlow.IsShortestAugmentingPathStep tail head s t c (flows n) (flows (n + 1)) := by
  rcases hshort.step n hn with ⟨ε, hε, hnext⟩
  refine
    ⟨hshort.feasible n, hshort.feasible (n + 1), ε, paths n,
      hshort.shortest n hn, hε.2.1, hε.2.2, hnext⟩

end AugmentingPathsAlgorithm

/-- A positive integer `D` is a common denominator for the positive capacities when every positive
capacity can be written with denominator `D`. -/
@[expose]
def IsCommonPositiveCapacityDenominator (c : A → ℝ) (D : ℕ) : Prop :=
  0 < D ∧
    ∀ e, 0 < c e → ∃ m : ℤ, c e = (m : ℝ) / D

/-- A least common denominator for the positive capacities is a common denominator with minimal
positive value. -/
@[expose]
def IsLeastCommonPositiveCapacityDenominator (c : A → ℝ) (D : ℕ) : Prop :=
  IsCommonPositiveCapacityDenominator c D ∧
    ∀ D', IsCommonPositiveCapacityDenominator c D' → D ≤ D'

/-- Augmenting a feasible flow along a residual `s,t`-path by
its bottleneck value increases the flow value by exactly that augmentation amount. -/
private lemma stFlowValue_augmentFlow_eq_add_ofBottleneck
    (tail head : A → V) (s t : V) (c x : A → ℝ)
    (hst : s ≠ t) (hx : IsFeasibleSTFlow tail head s t c x)
    {P : List (ResidualArc A)} {ε : ℝ}
    (hε : IsBottleneckAugmentation tail head s t c x P ε) :
    stFlowValue tail head s (augment_flow x ε P) =
      stFlowValue tail head s x + ε :=
  stFlowValue_augmentFlow_eq_add tail head s t c x hst hε.1

/-- If an augmenting-paths algorithm terminates, then the terminal flow is a maximum feasible
`s,t`-flow. -/
theorem IsAugmentingPathsAlgorithm.isMaximumSTFlow_of_stopsAt
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths)
    {k : ℕ} (hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k) (hst : s ≠ t) :
    IsMaximumSTFlow tail head s t c (flows k) := by
  exact
    (isMaximumSTFlow_iff_noResidualSTPath tail head c (flows k) s t hst
      (halg.feasible k)).2 hk

omit [DecidableEq A] in
/-- An active residual arc has scaled integral residual
capacity whenever the current flow and capacities share the common denominator `D`. -/
private lemma activeResidualArc_scaledCapacity
    (tail head : A → V) (s t : V) (c x : A → ℝ) (D : ℕ)
    (hx : IsFeasibleSTFlow tail head s t c x)
    (hD : IsCommonPositiveCapacityDenominator c D)
    (hxScaled : ∀ e, ∃ z : ℤ, ((D : ℝ) * x e) = z)
    {a : ResidualArc A} (ha : IsActiveResidualArc c x a) :
    ∃ z : ℤ, 0 < z ∧ ((D : ℝ) * residual_arc_capacity c x a) = z := by
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast hD.1
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  rcases a with ⟨e, orientation⟩
  cases orientation with
  | forward =>
      have hx_nonneg : 0 ≤ x e := hx.nonneg e
      have hslack_pos : 0 < c e - x e := by
        simpa [IsActiveResidualArc, residual_arc_capacity] using ha
      have hc_pos : 0 < c e := by
        linarith
      rcases hD.2 e hc_pos with ⟨m, hm⟩
      rcases hxScaled e with ⟨zx, hzx⟩
      have hDc : (D : ℝ) * c e = m := by
        rw [hm]
        field_simp [hDne]
      refine ⟨m - zx, ?_, ?_⟩
      · have hscaled_pos : 0 < (D : ℝ) * residual_arc_capacity c x ⟨e, .forward⟩ := by
          simpa [residual_arc_capacity] using mul_pos hDpos hslack_pos
        have hscaled_eq :
            ((m - zx : ℤ) : ℝ) = (D : ℝ) * residual_arc_capacity c x ⟨e, .forward⟩ := by
          calc
            ((m - zx : ℤ) : ℝ) = (m : ℝ) - (zx : ℝ) := by norm_num
            _ = (D : ℝ) * c e - (D : ℝ) * x e := by rw [hDc, hzx]
            _ = (D : ℝ) * residual_arc_capacity c x ⟨e, .forward⟩ := by
                  simp [residual_arc_capacity]
                  ring
        have : 0 < ((m - zx : ℤ) : ℝ) := by
          rwa [hscaled_eq]
        exact_mod_cast this
      · have hscaled_eq :
            ((m - zx : ℤ) : ℝ) = (D : ℝ) * residual_arc_capacity c x ⟨e, .forward⟩ := by
          calc
            ((m - zx : ℤ) : ℝ) = (m : ℝ) - (zx : ℝ) := by norm_num
            _ = (D : ℝ) * c e - (D : ℝ) * x e := by rw [hDc, hzx]
            _ = (D : ℝ) * residual_arc_capacity c x ⟨e, .forward⟩ := by
                  simp [residual_arc_capacity]
                  ring
        simpa [hscaled_eq]
  | backward =>
      rcases hxScaled e with ⟨zx, hzx⟩
      refine ⟨zx, ?_, ?_⟩
      · have hscaled_pos : 0 < (D : ℝ) * residual_arc_capacity c x ⟨e, .backward⟩ := by
          simpa [IsActiveResidualArc, residual_arc_capacity] using mul_pos hDpos ha
        have : 0 < (zx : ℝ) := by
          simpa [residual_arc_capacity, hzx] using hscaled_pos
        exact_mod_cast this
      · simpa [residual_arc_capacity] using hzx

/-- The bottleneck augmentation is at least `1 / D`, and
augmenting preserves the scaled-integrality invariant with denominator `D`. -/
private lemma bottleneckLowerBoundAndScaledIntegrality_next
    (tail head : A → V) (s t : V) (c x : A → ℝ) (D : ℕ)
    (hx : IsFeasibleSTFlow tail head s t c x)
    (hD : IsCommonPositiveCapacityDenominator c D)
    (hxScaled : ∀ e, ∃ z : ℤ, ((D : ℝ) * x e) = z)
    {P : List (ResidualArc A)} {ε : ℝ}
    (hε : IsBottleneckAugmentation tail head s t c x P ε) :
    (1 / (D : ℝ)) ≤ ε ∧
      ∀ e, ∃ z : ℤ, ((D : ℝ) * augment_flow x ε P e) = z := by
  rcases hε with ⟨hP, _, a, haP, hEq⟩
  have ha_active : IsActiveResidualArc c x a := hP.2.1 a haP
  rcases activeResidualArc_scaledCapacity tail head s t c x D hx hD hxScaled ha_active with
    ⟨zε, hzε_pos, hzε_cap⟩
  have hzε : ((D : ℝ) * ε) = zε := by
    simpa [hEq] using hzε_cap
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast hD.1
  constructor
  · have hone_le : (1 : ℝ) ≤ (D : ℝ) * ε := by
      have hone_le_int : (1 : ℤ) ≤ zε := by
        omega
      have hone_le_real : (1 : ℝ) ≤ (zε : ℝ) := by
        exact_mod_cast hone_le_int
      simpa [hzε] using hone_le_real
    exact (div_le_iff₀ hDpos).2 (by simpa [mul_comm] using hone_le)
  · intro e
    rcases hxScaled e with ⟨zx, hzx⟩
    refine
      ⟨zx + zε * (residual_forward_use_count P e : ℤ) -
          zε * (residual_backward_use_count P e : ℤ), ?_⟩
    calc
      (D : ℝ) * augment_flow x ε P e =
          (D : ℝ) * x e + ((D : ℝ) * ε) * (residual_forward_use_count P e : ℝ) -
            ((D : ℝ) * ε) * (residual_backward_use_count P e : ℝ) := by
              rw [augmentFlow_apply]
              ring
      _ = (zx : ℝ) + (zε : ℝ) * (residual_forward_use_count P e : ℝ) -
            (zε : ℝ) * (residual_backward_use_count P e : ℝ) := by
              rw [hzx, hzε]
      _ =
          ((zx + zε * (residual_forward_use_count P e : ℤ) -
              zε * (residual_backward_use_count P e : ℤ) : ℤ) : ℝ) := by
              push_cast
              ring

omit [Fintype A] [DecidableEq A] in
/-- Integral capacities have `D = 1` as a least common
positive denominator. -/
private lemma integralCapacitiesHaveUnitDenominator
    (c : A → ℝ) (hC : IsIntegralSTFlow c) :
    IsLeastCommonPositiveCapacityDenominator c 1 := by
  constructor
  · constructor
    · norm_num
    · intro e he
      rcases hC e with ⟨z, hz⟩
      exact ⟨z, by simpa using hz⟩
  · intro D hD
    exact Nat.succ_le_of_lt hD.1

/-- One bottleneck augmentation of an integral feasible flow
along integral capacities remains integral. -/
private lemma integralAugmentFlow_of_bottleneck
    (tail head : A → V) (s t : V) (c x : A → ℝ)
    (hx : IsFeasibleSTFlow tail head s t c x)
    (hxInt : IsIntegralSTFlow x) (hC : IsIntegralSTFlow c)
    {P : List (ResidualArc A)} {ε : ℝ}
    (hε : IsBottleneckAugmentation tail head s t c x P ε) :
    IsIntegralSTFlow (augment_flow x ε P) := by
  have hUnitCommon : IsCommonPositiveCapacityDenominator c 1 :=
    (integralCapacitiesHaveUnitDenominator c hC).1
  have hxScaled : ∀ e, ∃ z : ℤ, (((1 : ℕ) : ℝ) * x e) = z := by
    intro e
    rcases hxInt e with ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  have hnext :=
    (bottleneckLowerBoundAndScaledIntegrality_next tail head s t c x 1 hx hUnitCommon hxScaled
      hε).2
  intro e
  rcases hnext e with ⟨z, hz⟩
  exact ⟨z, by simpa using hz⟩

/-- If `D` is a common positive denominator of the positive capacities, then every
augmenting-paths algorithm terminates. -/
theorem IsAugmentingPathsAlgorithm.terminates_of_commonPositiveCapacityDenominator
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths) (D : ℕ)
    (hD : IsCommonPositiveCapacityDenominator c D) (hst : s ≠ t) :
    ∃ k, AugmentingPathsAlgorithm.StopsAt tail head s t c flows k := by
  classical
  by_contra hstop
  let B : ℝ := Finset.sum (outgoingArcs tail s) c
  let N : ℕ := ⌊(D : ℝ) * B⌋₊ + 1
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast hD.1
  have hnever : ∀ n, ¬ AugmentingPathsAlgorithm.StopsAt tail head s t c flows n := by
    intro n hn
    exact hstop ⟨n, hn⟩
  have hscaled :
      ∀ n e, ∃ z : ℤ, ((D : ℝ) * flows n e) = z := by
    intro n
    induction n with
    | zero =>
        intro e
        refine ⟨0, ?_⟩
        simp [halg.start_eq_zero]
    | succ n ih =>
        intro e
        rcases halg.step n (hnever n) with ⟨ε, hε, hnext⟩
        have hnextScaled :=
          (bottleneckLowerBoundAndScaledIntegrality_next tail head s t c (flows n) D
            (halg.feasible n) hD (fun a ↦ ih a) hε).2 e
        simpa [hnext] using hnextScaled
  have hvalueLower :
      ∀ n : ℕ, ((n : ℝ) / D) ≤ stFlowValue tail head s (flows n) := by
    intro n
    induction n with
    | zero =>
        simp [halg.start_eq_zero, stFlowValue, incoming_def, outgoing_def]
    | succ n ih =>
        rcases halg.step n (hnever n) with ⟨ε, hε, hnext⟩
        have hεlb :
            (1 / (D : ℝ)) ≤ ε :=
          (bottleneckLowerBoundAndScaledIntegrality_next tail head s t c (flows n) D
            (halg.feasible n) hD (fun a ↦ hscaled n a) hε).1
        have hvalue :
            stFlowValue tail head s (flows (n + 1)) =
              stFlowValue tail head s (flows n) + ε := by
          rw [hnext]
          exact stFlowValue_augmentFlow_eq_add_ofBottleneck tail head s t c (flows n) hst
            (halg.feasible n) hε
        have hsum :
            (n : ℝ) / D + 1 / (D : ℝ) ≤ stFlowValue tail head s (flows n) + ε := by
          exact add_le_add ih hεlb
        have hsucc :
            (((n + 1 : ℕ) : ℝ) / D) = (n : ℝ) / D + 1 / (D : ℝ) := by
          calc
            (((n + 1 : ℕ) : ℝ) / D) = ((n : ℝ) + 1) / D := by
              norm_num [Nat.cast_add]
            _ = (n : ℝ) / D + 1 / (D : ℝ) := by
              field_simp [hDpos.ne']
        rw [hvalue, hsucc]
        exact hsum
  have hupper : stFlowValue tail head s (flows N) ≤ B := by
    exact stFlowValue_le_totalOutgoingCapacity tail head s t c (flows N) (halg.feasible N)
  have hB_lt : B < (N : ℝ) / D := by
    have hlt : (D : ℝ) * B < (N : ℝ) := by
      simpa [N] using (Nat.lt_floor_add_one ((D : ℝ) * B))
    exact (lt_div_iff₀ hDpos).2 (by simpa [mul_comm] using hlt)
  have hlow_upper : (N : ℝ) / D ≤ B := le_trans (hvalueLower N) hupper
  exact (not_lt_of_ge hlow_upper hB_lt).elim

/-- If `D` is the least common denominator of the positive capacities, then every
augmenting-paths algorithm terminates. -/
theorem IsAugmentingPathsAlgorithm.terminates_of_leastCommonPositiveCapacityDenominator
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths) (D : ℕ)
    (hD : IsLeastCommonPositiveCapacityDenominator c D) (hst : s ≠ t) :
    ∃ k, AugmentingPathsAlgorithm.StopsAt tail head s t c flows k :=
  IsAugmentingPathsAlgorithm.terminates_of_commonPositiveCapacityDenominator
    tail head s t c flows paths halg D hD.1 hst

/-- With integral capacities, the augmenting-paths algorithm terminates at
an integral maximum `s,t`-flow. -/
theorem IsAugmentingPathsAlgorithm.terminates_with_integralMaximumSTFlow
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths)
    (hC : IsIntegralSTFlow c) (hst : s ≠ t) :
    ∃ k,
      AugmentingPathsAlgorithm.StopsAt tail head s t c flows k ∧
        IsIntegralMaximumSTFlow tail head s t c (flows k) := by
  classical
  have hUnit : IsLeastCommonPositiveCapacityDenominator c 1 :=
    integralCapacitiesHaveUnitDenominator c hC
  rcases IsAugmentingPathsAlgorithm.terminates_of_leastCommonPositiveCapacityDenominator
      tail head s t c flows paths halg 1 hUnit hst with ⟨k₀, hk₀⟩
  let k : ℕ := Nat.find ⟨k₀, hk₀⟩
  have hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k := Nat.find_spec ⟨k₀, hk₀⟩
  have hkmin :
      ∀ n, n < k → ¬ AugmentingPathsAlgorithm.StopsAt tail head s t c flows n := by
    intro n hn hstop
    exact Nat.find_min (H := ⟨k₀, hk₀⟩) hn hstop
  have hIntegralUpTo :
      ∀ n, n ≤ k → IsIntegralSTFlow (flows n) := by
    intro n
    induction n with
    | zero =>
        intro hn e
        refine ⟨0, ?_⟩
        simp [halg.start_eq_zero]
    | succ n ih =>
        intro hnk
        have hlt : n < k := Nat.lt_of_succ_le hnk
        have hInt : IsIntegralSTFlow (flows n) := ih (Nat.le_of_lt hlt)
        rcases halg.step n (hkmin n hlt) with ⟨ε, hε, hnext⟩
        have hnextInt :
            IsIntegralSTFlow (augment_flow (flows n) ε (paths n)) :=
          integralAugmentFlow_of_bottleneck tail head s t c (flows n)
            (halg.feasible n) hInt hC hε
        simpa [hnext] using hnextInt
  refine ⟨k, hk, ?_⟩
  refine
    { isMaximumSTFlow :=
        IsAugmentingPathsAlgorithm.isMaximumSTFlow_of_stopsAt
          tail head s t c flows paths halg hk hst
      isIntegralSTFlow := hIntegralUpTo k le_rfl }

omit [Fintype A] [DecidableEq A] in
/-- A terminal stage excludes the sink from the reachable
source side, because any generalized residual path to `t` would contradict `StopsAt`. -/
private lemma target_not_mem_reachableFromSource_at_termination
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) {k : ℕ}
    (hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k) (hst : s ≠ t) :
    t ∉ reachableFromSource tail head c (flows k) s := by
  rw [reachableFromSource_eq_residualReachableSet]
  exact (isSTCutSide_residualReachableSet tail head c (flows k) s t hst hk).2

/-- At a terminal stage, the residual-reachable vertices form an `s,t`-cut side. -/
theorem IsAugmentingPathsAlgorithm.reachableFromSource_isSTCutSide_of_stopsAt
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths)
    {k : ℕ} (hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k) (hst : s ≠ t) :
    IsSTCutSide s t (reachableFromSource tail head c (flows k) s) := by
  constructor
  · -- The empty generalized path keeps the source on the reachable side.
    exact source_mem_reachableFromSource tail head c (flows k) s
  · -- Termination excludes any realized residual path from `s` to `t`.
    exact target_not_mem_reachableFromSource_at_termination tail head s t c flows hk hst

/-- At termination, the reachable-source cut attains the value of the terminal flow. -/
theorem IsAugmentingPathsAlgorithm.cutCapacity_reachableFromSource_eq_stFlowValue_of_stopsAt
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths)
    {k : ℕ} (hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k) (hst : s ≠ t) :
    cutCapacity tail head c (reachableFromSource tail head c (flows k) s) =
      stFlowValue tail head s (flows k) := by
  rw [reachableFromSource_eq_residualReachableSet]
  exact (stFlowValue_eq_cutCapacity_residualReachableSet
    tail head c (flows k) s t (halg.feasible k) hst hk).symm

/-- At termination, the residual-reachable vertices form a minimum `s,t`-cut side. -/
theorem IsAugmentingPathsAlgorithm.reachableFromSource_isMinimumSTCut_of_stopsAt
    (tail head : A → V) (s t : V) (c : A → ℝ)
    (flows : ℕ → A → ℝ) (paths : ℕ → List (ResidualArc A))
    (halg : IsAugmentingPathsAlgorithm tail head s t c flows paths)
    {k : ℕ} (hk : AugmentingPathsAlgorithm.StopsAt tail head s t c flows k) (hst : s ≠ t) :
    IsMinimumSTCut tail head c s t (reachableFromSource tail head c (flows k) s) := by
  let S := reachableFromSource tail head c (flows k) s
  have hcut :
      IsSTCutSide s t S := by
    simpa [S] using
      IsAugmentingPathsAlgorithm.reachableFromSource_isSTCutSide_of_stopsAt
        tail head s t c flows paths halg hk hst
  have heq :
      stFlowValue tail head s (flows k) = cutCapacity tail head c S := by
    symm
    simpa [S] using
      IsAugmentingPathsAlgorithm.cutCapacity_reachableFromSource_eq_stFlowValue_of_stopsAt
        tail head s t c flows paths halg hk hst
  exact isMinimumSTCut_of_stFlowValue_eq_cutCapacity
    tail head c (flows k) s t S (halg.feasible k) hcut heq

end NetworkFlow
