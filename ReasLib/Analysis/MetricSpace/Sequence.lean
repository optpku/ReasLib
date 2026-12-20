/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen, Yifan Bai, Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Topology.UrysohnsLemma
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.Positivity
public import ReasLib.Algebra.Order.Ring.Abs

/-!
# Sequences in metric spaces

This module relates epsilon–index definitions of convergence, Cauchy sequences,
and subsequential limits to the filter and completeness formulations. It also
characterizes convergence in Euclidean space and in the complex numbers
coordinatewise, identifies uniform convergence on a compact interval with
convergence in the sup metric, and characterizes closure by convergent sequences.

If successive distances tend to zero, the set of cluster points of a sequence
in a compact metric space is connected. In a finite-dimensional real normed
space, a bounded sequence with successive differences tending to zero has a
compact, connected cluster set.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 1.1.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 2.
-/

@[expose] public section

/-- The real sequence of powers of minus one is not Cauchy. -/
theorem Real.not_cauchySeq_neg_one_pow : ¬ CauchySeq (fun n : ℕ => (-1 : ℝ) ^ n) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h 1 (by norm_num)
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq, abs_neg_one_pow_sub_pow_succ] at hdist
  exact (by norm_num : ¬ (2 : ℝ) < 1) hdist

/-- A real sequence converges from a starting index when every positive error bounds all sufficiently late absolute differences. -/
def RealSeqConvergesFrom (x : Nat -> Real) (m : Nat) (x0 : Real) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, |x0 - x n| ≤ ε

/-- An integer-indexed metric sequence converges from a starting index when each positive error eventually bounds its distances to the limit. -/
def MetricSeqConvergesFrom {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, dist (x n) x0 ≤ ε

/-- A sequence converges for an explicit distance when each positive error bounds all distances beyond a threshold at least the starting index. -/
def SeqConvergesFromWith {X : Type*} (d : X → X → ℝ)
    (x : ℕ → X) (m : ℕ) (x0 : X) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, d (x n) x0 ≤ ε

/-- The difference between two distances is bounded by the cross distances. -/
theorem abs_dist_sub_dist_le {X : Type*} [MetricSpace X] (a b c d : X) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  simpa [Real.dist_eq] using (dist_dist_dist_le a b c d)

/-- If two metric sequences converge from index one, their pairwise distances converge. -/
theorem dist_seq_converges_of_converges {X : Type*} [MetricSpace X]
    (x y : ℕ → X) (x0 y0 : X) :
    SeqConvergesFromWith (d := dist) x 1 x0 →
      SeqConvergesFromWith (d := dist) y 1 y0 →
      RealSeqConvergesFrom (fun n => dist (x n) (y n)) 1 (dist x0 y0) := by
  intro hx hy
  unfold RealSeqConvergesFrom
  intro ε hε
  unfold SeqConvergesFromWith at hx hy
  rcases hx (ε / 2) (half_pos hε) with ⟨N1, hN1, hxN1⟩
  rcases hy (ε / 2) (half_pos hε) with ⟨N2, hN2, hyN2⟩
  refine ⟨max N1 N2, le_trans hN1 (le_max_left _ _), ?_⟩
  intro n hn
  have hxN : dist x0 (x n) ≤ ε / 2 := by
    simpa [dist_comm] using hxN1 n (le_trans (le_max_left _ _) hn)
  have hyN : dist y0 (y n) ≤ ε / 2 := by
    simpa [dist_comm] using hyN2 n (le_trans (le_max_right _ _) hn)
  have hdist := abs_dist_sub_dist_le x0 y0 (x n) (y n)
  have hsum : dist x0 (x n) + dist y0 (y n) ≤ ε / 2 + ε / 2 :=
    add_le_add hxN hyN
  simpa [add_halves] using le_trans hdist hsum

/-- Pointwise domination of distances transfers bounded-start convergence. -/
lemma seqConvergesFromWith_of_le {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} (h : ∀ u v, d1 u v ≤ d2 u v) :
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0 := by
  intro hconv
  unfold SeqConvergesFromWith at hconv ⊢
  intro ε hε
  rcases hconv ε hε with ⟨N, hNm, hbound⟩
  refine ⟨N, hNm, ?_⟩
  intro n hn
  have hle : d1 (x n) x0 ≤ d2 (x n) x0 := h (x n) x0
  exact le_trans hle (hbound n hn)

/-- Domination by a positive constant multiple of a distance transfers bounded-start convergence. -/
lemma seqConvergesFromWith_of_le_mul {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} {C : ℝ} (hC : 0 < C)
    (h : ∀ u v, d1 u v ≤ C * d2 u v) :
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0 := by
  intro hconv
  unfold SeqConvergesFromWith at hconv ⊢
  intro ε hε
  have hε' : 0 < ε / C := div_pos hε hC
  rcases hconv (ε / C) hε' with ⟨N, hNm, hbound⟩
  refine ⟨N, hNm, ?_⟩
  intro n hn
  have hle : d1 (x n) x0 ≤ C * d2 (x n) x0 := h (x n) x0
  have hle' : C * d2 (x n) x0 ≤ C * (ε / C) := by
    exact mul_le_mul_of_nonneg_left (hbound n hn) (le_of_lt hC)
  have hCne : (C : ℝ) ≠ 0 := ne_of_gt hC
  have hCeq : C * (ε / C) = ε := by
    calc
      C * (ε / C) = C * ε / C := by
        exact (mul_div_assoc' C ε C)
      _ = ε := by
        exact mul_div_cancel_left₀ ε hCne
  calc
    d1 (x n) x0 ≤ C * d2 (x n) x0 := hle
    _ ≤ C * (ε / C) := hle'
    _ = ε := hCeq

/-- Every later tail of a convergent integer-indexed metric sequence converges to the same limit. -/
theorem MetricSeqConvergesFrom.tail {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X) :
    MetricSeqConvergesFrom x m x0 → ∀ m' ≥ m, MetricSeqConvergesFrom x m' x0 := by
  intro h m' hm'
  unfold MetricSeqConvergesFrom at h ⊢
  intro ε hε
  rcases h ε hε with ⟨N, hNm, hbound⟩
  refine ⟨max N m', ?_, ?_⟩
  · exact le_max_right N m'
  · intro n hn
    have hN : N ≤ n := le_trans (le_max_left N m') hn
    exact hbound n hN

/-- A real sequence converges to a limit if and only if its distances to that limit converge to zero. -/
lemma RealSeqConvergesFrom.dist_iff (m : Nat) (x : Nat → Real) (x0 : Real) :
    RealSeqConvergesFrom x m x0 ↔
      RealSeqConvergesFrom (fun n => dist (x n) x0) m 0 := by
  constructor
  · intro hx ε hε
    rcases hx ε hε with ⟨N, hNm, hN⟩
    refine ⟨N, hNm, ?_⟩
    intro n hn
    have h := hN n hn
    simpa [Real.dist_eq, abs_sub_comm] using h
  · intro hx ε hε
    rcases hx ε hε with ⟨N, hNm, hN⟩
    refine ⟨N, hNm, ?_⟩
    intro n hn
    have h := hN n hn
    simpa [Real.dist_eq, abs_sub_comm] using h

/-- Bounded-start metric convergence is equivalent to convergence along the filter at infinity. -/
lemma SeqConvergesFromWith.dist_iff_tendsto {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (x0 : X) :
    SeqConvergesFromWith dist x m x0 ↔ Filter.Tendsto x Filter.atTop (nhds x0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, _, hN⟩
    refine ⟨N, fun n hn => lt_of_le_of_lt (hN n hn) ?_⟩
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨max N m, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).le⟩

/-- Two limits of a bounded-start sequence in a metric space are equal. -/
theorem SeqConvergesFromWith.unique {X : Type*} [MetricSpace X]
    (x : ℕ → X) (m : ℕ) (x0 x1 : X) :
    SeqConvergesFromWith (d := dist) x m x0 →
      SeqConvergesFromWith (d := dist) x m x1 →
      x0 = x1 := by
  intro hx0 hx1
  exact tendsto_nhds_unique
    ((SeqConvergesFromWith.dist_iff_tendsto x m x0).mp hx0)
    ((SeqConvergesFromWith.dist_iff_tendsto x m x1).mp hx1)

/-- Bounded-start metric convergence is equivalent to convergence along the filter at infinity. -/
lemma MetricSeqConvergesFrom.iff_tendsto {X : Type*} [MetricSpace X] (x : ℤ → X) (m : ℤ) (x0 : X) :
    MetricSeqConvergesFrom x m x0 ↔ Filter.Tendsto x Filter.atTop (nhds x0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, _, hN⟩
    refine ⟨N, fun n hn => lt_of_le_of_lt (hN n hn) ?_⟩
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨max N m, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).le⟩

/-- Bounded-start real convergence is equivalent to convergence along the filter at infinity. -/
lemma RealSeqConvergesFrom.iff_tendsto (x : ℕ → ℝ) (m : ℕ) (x0 : ℝ) :
    RealSeqConvergesFrom x m x0 ↔ Filter.Tendsto x Filter.atTop (nhds x0) := by
  have h : RealSeqConvergesFrom x m x0 ↔ SeqConvergesFromWith dist x m x0 := by
    simp only [RealSeqConvergesFrom, SeqConvergesFromWith, Real.dist_eq, abs_sub_comm]
  exact h.trans (SeqConvergesFromWith.dist_iff_tendsto x m x0)

open Filter

/-- A sequence is a subsequence from a starting index when a strictly increasing index map stays above that index and produces the sequence. -/
def IsSubsequenceFrom {X : Type*} [MetricSpace X] (x : Nat -> X) (m : Nat) (y : Nat -> X) : Prop :=
  Exists fun n : Nat -> Nat =>
    And (StrictMono n) (And (forall j, m <= n j) (y = fun j => x (n j)))

/-- A point is a limit point from a starting index when every later tail meets every positive closed ball about the point. -/
def IsLimitPointSeqFrom {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) : Prop :=
  ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε

/-- A point is a limit point of a sequence from index `m` if every tail gets within any `ε > 0`. -/
lemma isLimitPointSeqFrom_iff {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) :
    IsLimitPointSeqFrom x m L ↔ ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε := by
  rfl

/-- A sequence is Cauchy from a starting index when every positive error bounds all pairwise distances beyond a threshold at least that index. -/
def IsCauchySeqFrom {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ j ≥ N, ∀ k ≥ N, dist (x j) (x k) < ε

/-- A Cauchy sequence from index `m` gives a `CauchySeq` for the shifted tail. -/
lemma isCauchySeqFrom_imp_cauchySeq_tail {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    IsCauchySeqFrom x m → CauchySeq (fun n => x (n + m)) := by
  intro h
  refine (Metric.cauchySeq_iff).2 ?_
  intro ε hε
  rcases h ε hε with ⟨N, hNm, hN⟩
  refine ⟨N - m, ?_⟩
  intro j hj k hk
  have hj' : N ≤ j + m := (Nat.sub_le_iff_le_add).1 hj
  have hk' : N ≤ k + m := (Nat.sub_le_iff_le_add).1 hk
  exact hN (j + m) hj' (k + m) hk'

/-- A `CauchySeq` of the shifted tail yields a Cauchy sequence from index `m`. -/
lemma cauchySeq_tail_imp_isCauchySeqFrom {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    CauchySeq (fun n => x (n + m)) → IsCauchySeqFrom x m := by
  intro h
  intro ε hε
  rcases (Metric.cauchySeq_iff).1 h ε hε with ⟨N0, hN0⟩
  refine ⟨N0 + m, ?_, ?_⟩
  · exact Nat.le_add_left m N0
  · intro j hj k hk
    have hj0 : N0 ≤ j - m := Nat.le_sub_of_add_le hj
    have hk0 : N0 ≤ k - m := Nat.le_sub_of_add_le hk
    have hmj : m ≤ j := le_trans (Nat.le_add_left m N0) hj
    have hmk : m ≤ k := le_trans (Nat.le_add_left m N0) hk
    have hdist :
        dist (x ((j - m) + m)) (x ((k - m) + m)) < ε :=
      hN0 (j - m) hj0 (k - m) hk0
    have hjs : j - m + m = j := Nat.sub_add_cancel hmj
    have hks : k - m + m = k := Nat.sub_add_cancel hmk
    simpa [hjs, hks] using hdist

/-- A sequence is Cauchy from index `m` iff its shifted tail is a `CauchySeq`. -/
lemma isCauchySeqFrom_iff_cauchySeq_tail {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) :
    IsCauchySeqFrom x m ↔ CauchySeq (fun n => x (n + m)) := by
  constructor
  · intro h
    exact isCauchySeqFrom_imp_cauchySeq_tail x m h
  · intro h
    exact cauchySeq_tail_imp_isCauchySeqFrom x m h

/-- Extend the tail condition to any starting index. -/
private lemma extend_tail_close {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) (h : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∀ N, ∃ n ≥ N, dist (x n) L < ε := by
  intro ε hε N
  have hNm : m ≤ max N m := Nat.le_max_right _ _
  have hNmax : N ≤ max N m := Nat.le_max_left _ _
  rcases h ε hε (max N m) hNm with ⟨n, hn, hdist⟩
  exact ⟨n, le_trans hNmax hn, hdist⟩

/-- Every tail approaches a point arbitrarily closely if and only if a strictly increasing subsequence starting above the given index has distances tending to zero. -/
lemma limitPointSeqFrom_iff_subseq_tendsto {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) :
    (∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ m ≤ n 0 ∧
        Tendsto (fun j => dist (x (n j)) L) atTop (nhds 0) := by
  constructor
  · intro h
    classical
    have h' :
        ∀ ε > 0, ∀ N, ∃ n ≥ N, dist (x n) L < ε :=
      extend_tail_close x m L h
    let chooseIndex : ℕ → ℕ → ℕ := fun k N =>
      Classical.choose
        (h' ((1 : ℝ) / ((k : ℝ) + 1)) (one_div_pos.mpr (by positivity)) N)
    have chooseIndex_spec :
        ∀ k N, N ≤ chooseIndex k N ∧
          dist (x (chooseIndex k N)) L < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k N
      have hspec :=
        Classical.choose_spec
          (h' ((1 : ℝ) / ((k : ℝ) + 1)) (one_div_pos.mpr (by positivity)) N)
      simpa [chooseIndex] using hspec
    let n : ℕ → ℕ :=
      Nat.rec (chooseIndex 0 m) (fun k nk => chooseIndex (k + 1) (nk + 1))
    have hn0 : m ≤ n 0 := by
      have hspec := chooseIndex_spec 0 m
      change m ≤ chooseIndex 0 m
      exact hspec.1
    have hn_step : ∀ k, n k + 1 ≤ n (k + 1) := by
      intro k
      have hspec := chooseIndex_spec (k + 1) (n k + 1)
      change n k + 1 ≤ chooseIndex (k + 1) (n k + 1)
      exact hspec.1
    have hlt : ∀ k, n k < n (k + 1) := by
      intro k
      have hstep := hn_step k
      have hlt' : n k < n k + 1 := Nat.lt_succ_self (n k)
      exact lt_of_lt_of_le hlt' hstep
    have hstrict : StrictMono n := strictMono_nat_of_lt_succ hlt
    have hbound : ∀ k, dist (x (n k)) L < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      cases k with
      | zero =>
          have hspec := chooseIndex_spec 0 m
          simpa [n] using hspec.2
      | succ k =>
          have hspec := chooseIndex_spec (k + 1) (n k + 1)
          simpa [n] using hspec.2
    have hle : ∀ k, dist (x (n k)) L ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      exact le_of_lt (hbound k)
    have hnonneg : ∀ k, 0 ≤ dist (x (n k)) L := by
      intro k
      exact dist_nonneg
    have hTendsto :
        Tendsto (fun j => dist (x (n j)) L) atTop (nhds 0) :=
      squeeze_zero hnonneg hle (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ⟨n, hstrict, hn0, hTendsto⟩
  · intro h
    rcases h with ⟨n, hn, hm, hlim⟩
    intro ε hε N hN
    have hεevent :
        ∀ᶠ j in atTop, dist (x (n j)) L < ε :=
      Filter.Tendsto.eventually_lt_const (u := ε) (v := 0) hε hlim
    have hNevent : ∀ᶠ j in atTop, N ≤ n j := by
      have htendsto : Tendsto n atTop atTop := StrictMono.tendsto_atTop hn
      rcases (tendsto_atTop_atTop.1 htendsto N) with ⟨i, hi⟩
      have hi' : ∀ j ≥ i, N ≤ n j := by
        intro j hj
        exact hi j hj
      exact (eventually_atTop.2 ⟨i, hi'⟩)
    have hboth : ∀ᶠ j in atTop, N ≤ n j ∧ dist (x (n j)) L < ε :=
      hNevent.and hεevent
    rcases (eventually_atTop.1 hboth) with ⟨j, hj⟩
    have hj' : N ≤ n j ∧ dist (x (n j)) L < ε := hj j (le_rfl)
    exact ⟨n j, hj'.1, hj'.2⟩

/-- Extend a tail distance bound to any index beyond `N0 + m`. -/
private lemma dist_lt_of_tail_bound {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) (x0 : X) {N0 j : ℕ} {r : ℝ}
    (h : ∀ n ≥ N0, dist (x (n + m)) x0 < r) (hj : N0 + m ≤ j) :
    dist (x j) x0 < r := by
  have hjN0 : N0 ≤ j - m := Nat.le_sub_of_add_le hj
  have hmj : m ≤ j := le_trans (Nat.le_add_left m N0) hj
  have hjdist' : dist (x ((j - m) + m)) x0 < r := h (j - m) hjN0
  have hjs : j - m + m = j := Nat.sub_add_cancel hmj
  simpa [hjs] using hjdist'

/-- Convergence of a shifted tail implies the Cauchy condition from its starting index. -/
lemma convergentSeqFrom_isCauchy {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) {x0 : X}
    (hx : Tendsto (fun n => x (n + m)) atTop (nhds x0)) : IsCauchySeqFrom x m := by
  intro ε hε
  have hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (x (n + m)) x0 < ε :=
    (Metric.tendsto_atTop.1 hx)
  have hε2 : 0 < ε / 2 := by
    linarith
  rcases hconv (ε / 2) hε2 with ⟨N0, hN0⟩
  refine ⟨N0 + m, ?_, ?_⟩
  · exact Nat.le_add_left m N0
  · intro j hj k hk
    have hjdist : dist (x j) x0 < ε / 2 :=
      dist_lt_of_tail_bound x m x0 hN0 hj
    have hkdist : dist (x k) x0 < ε / 2 :=
      dist_lt_of_tail_bound x m x0 hN0 hk
    have hkdist' : dist x0 (x k) < ε / 2 := by
      have hkc : dist x0 (x k) = dist (x k) x0 := dist_comm _ _
      simpa [hkc] using hkdist
    have hsum : dist (x j) x0 + dist x0 (x k) < ε := by
      linarith [hjdist, hkdist']
    have htri : dist (x j) (x k) ≤ dist (x j) x0 + dist x0 (x k) :=
      dist_triangle (x j) x0 (x k)
    exact lt_of_le_of_lt htri hsum

/-- Pick a subsequence index beyond `N` that is `ε`-close to `x0`. -/
private lemma exists_subseq_index_close {X : Type*} [MetricSpace X] (x : ℕ → X)
    {x0 : X} {n : ℕ → ℕ} (hn : StrictMono n)
    (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ j, N ≤ n j ∧ dist (x (n j)) x0 < ε := by
  have hconv : ∀ ε > 0, ∃ J, ∀ j ≥ J, dist (x (n j)) x0 < ε :=
    Metric.tendsto_atTop.1 hsub
  rcases hconv ε hε with ⟨J0, hJ0⟩
  rcases (tendsto_atTop_atTop.1 hn.tendsto_atTop N) with ⟨J1, hJ1⟩
  let J := max J0 J1
  refine ⟨J, ?_, ?_⟩
  · have hJ1' : J1 ≤ J := Nat.le_max_right _ _
    exact hJ1 J hJ1'
  · have hJ0' : J0 ≤ J := Nat.le_max_left _ _
    exact hJ0 J hJ0'

/-- A Cauchy sequence from a starting index converges along its shifted tail whenever a subsequence above that index converges. -/
lemma tendsto_of_cauchySeqFrom_of_subseq_tendsto {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) {x0 : X} (hx : IsCauchySeqFrom x m) {n : ℕ → ℕ} (hn : StrictMono n)
    (hnm : ∀ j, m ≤ n j) (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) :
    Tendsto (fun k => x (k + m)) atTop (nhds x0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := by
    linarith
  rcases hx (ε / 2) hε2 with ⟨N0, hN0m, hN0⟩
  have hsubseq :
      ∃ j, N0 ≤ n j ∧ dist (x (n j)) x0 < ε / 2 :=
    exists_subseq_index_close (x := x) (x0 := x0) hn hsub (N := N0) hε2
  rcases hsubseq with ⟨j0, hj0N0, hj0dist⟩
  refine ⟨N0, ?_⟩
  intro k hk
  have hk' : N0 ≤ k + m := by
    exact le_trans hk (Nat.le_add_right _ _)
  have hdist1 : dist (x (k + m)) (x (n j0)) < ε / 2 :=
    hN0 (k + m) hk' (n j0) hj0N0
  have hsum : dist (x (k + m)) (x (n j0)) + dist (x (n j0)) x0 < ε := by
    linarith [hdist1, hj0dist]
  have htri :
      dist (x (k + m)) x0 ≤
        dist (x (k + m)) (x (n j0)) + dist (x (n j0)) x0 :=
    dist_triangle (x (k + m)) (x (n j0)) x0
  exact lt_of_le_of_lt htri hsum

/-- Every subsequence of a sequence that is Cauchy from a starting index is Cauchy from zero. -/
lemma cauchySeqFrom_subseq {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (y : ℕ → X)
    (hx : IsCauchySeqFrom x m) (hsub : IsSubsequenceFrom x m y) :
    IsCauchySeqFrom y 0 := by
  rcases hsub with ⟨n, hn, hnm, rfl⟩
  intro ε hε
  rcases hx ε hε with ⟨N, hNm, hN⟩
  refine ⟨N, ?_, ?_⟩
  · exact Nat.zero_le N
  · intro j hj k hk
    have hj' : N ≤ n j := le_trans hj (hn.id_le j)
    have hk' : N ≤ n k := le_trans hk (hn.id_le k)
    exact hN (n j) hj' (n k) hk'

/-- A metric space is sequentially complete when every Cauchy sequence converges to a point of the space. -/
def IsCompleteMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ L : X, Tendsto x atTop (nhds L)

/-- Sequential completeness of a metric space is equivalent to completeness of its uniform space. -/
theorem isCompleteMetricSpace_iff_completeSpace (X : Type*) [MetricSpace X] :
    IsCompleteMetricSpace X ↔ CompleteSpace X := by
  constructor
  · intro hX
    refine Metric.complete_of_cauchySeq_tendsto (α := X) ?_
    intro x hx
    exact hX x hx
  · intro hX
    intro x hx
    exact @cauchySeq_tendsto_of_complete X ℕ _ _ hX x hx

/-- A point approached arbitrarily closely by every tail is adherent to the set of values above the starting index. -/
lemma limitPointSeqFrom_adherent_point {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (L : X)
    (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∃ a ∈ {a | ∃ n ≥ m, a = x n}, dist a L < ε := by
  intro ε hε
  rcases hL ε hε m le_rfl with ⟨n, hn, hdist⟩
  refine ⟨x n, ⟨n, hn, rfl⟩, hdist⟩

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/-- A sequential cluster point admits a strictly increasing subsequence whose distances to
that point converge to zero. -/
lemma subseq_dist_tendsto_zero_of_mapClusterPt
    {x : ℕ → α} {y : α}
    (hy : MapClusterPt y Filter.atTop x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0) := by
  -- A sequential cluster point produces a strictly monotone extraction converging to `y`.
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hy
  refine ⟨ψ, hψmono, ?_⟩
  -- Rewriting that subsequence convergence in metric form gives the required distance limit.
  rw [show (fun n ↦ dist (x (ψ n)) y) = (fun n ↦ dist ((x ∘ ψ) n) y) by
    rfl]
  exact (tendsto_iff_dist_tendsto_zero).mp hψtendsto

/-- An antitone distance profile with a subsequence converging to zero implies convergence
of the whole sequence to the same point. -/
lemma tendsto_of_antitone_dist_subseq_tendsto_zero
    {x : ℕ → α} {y : α}
    (hAnti : Antitone (fun k ↦ dist (x k) y))
    (hSubseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds y) := by
  obtain ⟨ψ, hψmono, hψdist⟩ := hSubseq
  have hdist : Filter.Tendsto (fun k ↦ dist (x k) y) Filter.atTop (nhds 0) := by
    -- The monotone convergence criterion upgrades the subsequential distance limit to a full one.
    exact (tendsto_iff_tendsto_subseq_of_antitone hAnti hψmono.tendsto_atTop).2 hψdist
  -- In a pseudometric space, convergence is equivalent to the distance to the limit tending to
  -- zero.
  exact (tendsto_iff_dist_tendsto_zero).2 hdist

end

end

/-- A sequence is a subsequence of another when a strictly increasing reindexing
produces each of its terms. -/
@[expose] public def Function.IsSubsequence {X : Type*} (y x : ℕ → X) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y k = x (φ k)

/-- Every subsequence of a convergent sequence converges to the same limit. -/
public theorem Function.IsSubsequence.tendsto {X : Type*} [TopologicalSpace X]
    {y x : ℕ → X} {p : X} (hy : Function.IsSubsequence y x)
    (hx : Filter.Tendsto x Filter.atTop (nhds p)) :
    Filter.Tendsto y Filter.atTop (nhds p) := by
  obtain ⟨φ, hφ, hy⟩ := hy
  have heq : y = x ∘ φ := funext hy
  rw [heq]
  exact hx.comp hφ.tendsto_atTop

/-- A function converges to a point exactly when its distances to that point
are bounded pointwise by a real function converging to zero. -/
public theorem Metric.tendsto_iff_exists_distance_bound {ι X : Type*} [PseudoMetricSpace X]
    {F : Filter ι} {x : ι → X} {p : X} :
    Filter.Tendsto x F (nhds p) ↔
      ∃ a : ι → ℝ, (∀ i, dist (x i) p ≤ a i) ∧
        Filter.Tendsto a F (nhds (0 : ℝ)) := by
  constructor
  · intro hx
    exact ⟨fun i => dist (x i) p, fun _ => le_rfl,
      tendsto_iff_dist_tendsto_zero.mp hx⟩
  · rintro ⟨a, ha, hat⟩
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) ha hat)

open Set Filter Topology Bornology

section

variable {X : Type u} [MetricSpace X]

namespace Metric

/-- The distances from a compact set to a disjoint nonempty closed set have a positive lower
bound. -/
private lemma exists_positive_infDist_lower_bound_of_disjoint {A B : Set X} (hA : IsCompact A)
    (hBclosed : IsClosed B) (hBne : B.Nonempty) (hAB : Disjoint A B) :
    ∃ δ > 0, ∀ a ∈ A, δ ≤ Metric.infDist a B := by
  rw [Set.disjoint_left] at hAB
  -- Every point of `A` stays at positive distance from the closed set `B`.
  have hpos : ∀ a ∈ A, 0 < Metric.infDist a B := by
    intro a ha
    have hnotmem : a ∉ B := fun hb ↦ hAB ha hb
    exact (hBclosed.notMem_iff_infDist_pos hBne).mp hnotmem
  -- Compactness upgrades pointwise positivity to a uniform positive lower bound.
  obtain ⟨δ, hδ, hδlower⟩ :=
    hA.exists_forall_le' ((Metric.continuous_infDist_pt B).continuousOn) hpos
  exact ⟨δ, hδ, hδlower⟩

/-- A cluster point in `A` forces arbitrarily late visits arbitrarily close to `A`. -/
private lemma exists_ge_infDist_lt_of_mem_mapClusterPt {A : Set X} {a : X} {u : ℕ → X}
    (haA : a ∈ A)
    (ha : MapClusterPt a atTop u) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, Metric.infDist (u n) A < ε := by
  -- The cluster-point condition gives arbitrarily late terms inside every ball around `a`.
  have hfreq : ∃ᶠ n in atTop, u n ∈ Metric.ball a ε :=
    (mapClusterPt_iff_frequently.mp ha) (Metric.ball a ε) (Metric.ball_mem_nhds a hε)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnN, hnball⟩ := hfreq N
  refine ⟨n, hnN, lt_of_le_of_lt (Metric.infDist_le_dist_of_mem haA) ?_⟩
  simpa [Metric.mem_ball, dist_comm] using hnball

/-- If points of a nonempty set `A` have distance at least `δ` from `B`, then a point at
distance less than `δ / 3` from `A` has distance greater than `2 * δ / 3` from `B`. -/
private lemma two_thirds_gap_of_one_third_near_left {A B : Set X} (hAne : A.Nonempty) {δ : ℝ}
    (hlower : ∀ a ∈ A, δ ≤ Metric.infDist a B) {x : X} (hx : Metric.infDist x A < δ / 3) :
    2 * δ / 3 < Metric.infDist x B := by
  -- Pick a point of `A` close to `x` and compare distances through the Lipschitz control of `infDist`.
  obtain ⟨a, haA, hxa⟩ := (Metric.infDist_lt_iff hAne).mp hx
  have hδle : δ ≤ Metric.infDist x B + dist x a := by
    calc
      δ ≤ Metric.infDist a B := hlower a haA
      _ ≤ Metric.infDist x B + dist a x :=
        by
          simpa using
            (show Metric.infDist a B ≤ Metric.infDist x B + dist a x from
              Metric.infDist_le_infDist_add_dist)
      _ = Metric.infDist x B + dist x a := by rw [dist_comm]
  linarith

end Metric

/- Proof sketch: argue by contradiction, separating the cluster-point set into two disjoint closed
pieces with positive distance; then use `dist (u n) (u (n + 1)) → 0` and compactness to extract
a new cluster point whose distance to one piece lies strictly between `δ / 3` and `2 * δ / 3`,
contradicting the separation. -/
/-- Ostrowski's theorem. If a sequence `u` takes values in a compact set `C` and
`dist (u n) (u (n + 1)) → 0`, then its cluster-point set is connected. Every cluster point
lies in `C`, so the cluster-point set equals `C ∩ {x | MapClusterPt x atTop u}`. -/
public theorem IsCompact.isConnected_setOf_mapClusterPt_of_tendsto_dist_succ
    {C : Set X} {u : ℕ → X} (hC : IsCompact C) (huC : ∀ n, u n ∈ C)
    (hstep : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  classical
  let S : Set X := {x | MapClusterPt x atTop u}
  -- Compactness of `C` supplies at least one cluster point.
  have hSnonempty : S.Nonempty := by
    have hfreq : ∃ᶠ n in atTop, u n ∈ C :=
      (Eventually.of_forall huC : ∀ᶠ n in atTop, u n ∈ C).frequently
    obtain ⟨x, -, hxcluster⟩ := hC.exists_mapClusterPt_of_frequently hfreq
    exact ⟨x, hxcluster⟩
  -- The cluster-point set is closed, hence compact inside `C`.
  have hSclosed : IsClosed S := by
    simpa [S, MapClusterPt] using
      (isClosed_setOfPred_clusterPt : IsClosed {x | ClusterPt x (map u atTop)})
  have hSsubsetC : S ⊆ C := by
    intro x hx
    exact IsClosed.mem_of_mapClusterPt hC.isClosed hx (Filter.Eventually.of_forall huC)
  have hScompact : IsCompact S := hC.of_isClosed_subset hSclosed hSsubsetC
  change IsConnected S
  refine ⟨hSnonempty, ?_⟩
  by_contra hSnotpre
  -- A failure of preconnectedness yields a separation by closed sets.
  have hsep : ∃ U V, IsClosed U ∧ IsClosed V ∧ S ⊆ U ∪ V ∧ Disjoint U V ∧ ¬ S ⊆ U ∧ ¬ S ⊆ V := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hSclosed] at hSnotpre
    push Not at hSnotpre
    exact hSnotpre
  obtain ⟨U, V, hUclosed, hVclosed, hSUV, hUV, hSnotU, hSnotV⟩ := hsep
  let A : Set X := S ∩ U
  let B : Set X := S ∩ V
  have hUV' : ∀ ⦃x⦄, x ∈ U → x ∈ V → False := by
    rw [Set.disjoint_left] at hUV
    exact hUV
  have hAclosed : IsClosed A := hSclosed.inter hUclosed
  have hBclosed : IsClosed B := hSclosed.inter hVclosed
  have hAne : A.Nonempty := by
    obtain ⟨a, haS, haVnot⟩ := Set.not_subset.1 hSnotV
    have haU : a ∈ U := by
      rcases hSUV haS with haU | haV
      · exact haU
      · exact (haVnot haV).elim
    exact ⟨a, ⟨haS, haU⟩⟩
  have hBne : B.Nonempty := by
    obtain ⟨b, hbS, hbUnot⟩ := Set.not_subset.1 hSnotU
    have hbV : b ∈ V := by
      rcases hSUV hbS with hbU | hbV
      · exact (hbUnot hbU).elim
      · exact hbV
    exact ⟨b, ⟨hbS, hbV⟩⟩
  have hAdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hUV' hxA.2 hxB.2
  have hAcompact : IsCompact A := hScompact.of_isClosed_subset hAclosed (by
    intro x hx
    exact hx.1)
  have hAne_keep : A.Nonempty := hAne
  have hBne_keep : B.Nonempty := hBne
  obtain ⟨a₀, ha₀A⟩ := hAne
  obtain ⟨b₀, hb₀B⟩ := hBne
  have ha₀cluster : MapClusterPt a₀ atTop u := ha₀A.1
  have hb₀cluster : MapClusterPt b₀ atTop u := hb₀B.1
  -- The two closed pieces are separated by a uniform positive gap in `infDist`.
  obtain ⟨δ, hδpos, hδlower⟩ :=
    Metric.exists_positive_infDist_lower_bound_of_disjoint hAcompact hBclosed hBne_keep hAdisjoint
  have hδthird : 0 < δ / 3 := by linarith
  have hδtwo : δ / 3 < 2 * δ / 3 := by linarith
  -- For every late threshold `N`, one can find a first crossing index into the `2δ / 3`-neighborhood
  -- of `B`, while still staying outside the `δ / 3`-neighborhood of `B`.
  have hcross :
      ∀ N, ∃ n ≥ N, δ / 3 < Metric.infDist (u n) B ∧ Metric.infDist (u n) B < 2 * δ / 3 := by
    intro N
    obtain ⟨M, hMraw⟩ := Metric.tendsto_atTop.1 hstep (δ / 3) hδthird
    have hM : ∀ n ≥ M, dist (u n) (u (n + 1)) < δ / 3 := by
      intro n hn
      have hsmall := hMraw n hn
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist (u n) (u (n + 1)))] using hsmall
    obtain ⟨k, hk_ge, hkAnear⟩ :=
      Metric.exists_ge_infDist_lt_of_mem_mapClusterPt ha₀A ha₀cluster hδthird (max N M)
    have hkN : k ≥ N := le_trans (le_max_left N M) hk_ge
    have hkM : k ≥ M := le_trans (le_max_right N M) hk_ge
    have hkBfar : 2 * δ / 3 < Metric.infDist (u k) B :=
      Metric.two_thirds_gap_of_one_third_near_left hAne_keep hδlower hkAnear
    obtain ⟨j, hj_ge, hjBnear⟩ :=
      Metric.exists_ge_infDist_lt_of_mem_mapClusterPt hb₀B hb₀cluster hδthird (max (k + 1) M)
    have hjk : k < j := by
      exact lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans (le_max_left (k + 1) M) hj_ge)
    let Q : ℕ → Prop := fun n ↦ k < n ∧ n ≤ j ∧ Metric.infDist (u n) B < 2 * δ / 3
    have hQj : Q j := by
      refine ⟨hjk, le_rfl, lt_trans hjBnear hδtwo⟩
    let l : ℕ := Nat.find ⟨j, hQj⟩
    have hlQ : Q l := Nat.find_spec ⟨j, hQj⟩
    have hkl : k < l := hlQ.1
    have hlj : l ≤ j := hlQ.2.1
    have hlupper : Metric.infDist (u l) B < 2 * δ / 3 := hlQ.2.2
    have hlpos : 0 < l := lt_of_le_of_lt (Nat.zero_le k) hkl
    have hpred_ge_M : l - 1 ≥ M := by
      omega
    have hstep_small : dist (u (l - 1)) (u l) < δ / 3 := by
      have hstep_small' := hM (l - 1) hpred_ge_M
      have hlpred : l - 1 + 1 = l := Nat.sub_add_cancel (Nat.succ_le_of_lt hlpos)
      simpa [hlpred] using hstep_small'
    have hpred_far : 2 * δ / 3 ≤ Metric.infDist (u (l - 1)) B := by
      by_cases hl_eq : l = k + 1
      · have hl_sub : l - 1 = k := by
          omega
        simpa [hl_sub] using hkBfar.le
      · have hk_pred : k < l - 1 := by
          omega
        have hpred_lt : l - 1 < l := Nat.pred_lt hlpos.ne'
        have hnotQpred : ¬ Q (l - 1) := Nat.find_min ⟨j, hQj⟩ hpred_lt
        have hpred_le_j : l - 1 ≤ j := by
          omega
        have hpred_not_lt : ¬ Metric.infDist (u (l - 1)) B < 2 * δ / 3 := by
          intro hlt
          exact hnotQpred ⟨hk_pred, hpred_le_j, hlt⟩
        exact le_of_not_gt hpred_not_lt
    have hllower : δ / 3 < Metric.infDist (u l) B := by
      have hcompare : 2 * δ / 3 ≤ Metric.infDist (u l) B + dist (u (l - 1)) (u l) := by
        calc
          2 * δ / 3 ≤ Metric.infDist (u (l - 1)) B := hpred_far
          _ ≤ Metric.infDist (u l) B + dist (u (l - 1)) (u l) :=
            by
              simpa using
                (show
                  Metric.infDist (u (l - 1)) B ≤
                    Metric.infDist (u l) B + dist (u (l - 1)) (u l) from
                  Metric.infDist_le_infDist_add_dist)
      linarith
    exact ⟨l, le_trans hkN hkl.le, hllower, hlupper⟩
  -- These intermediate-distance indices produce a cluster point inside the closed middle band.
  have hfreq :
      ∃ᶠ n in atTop,
        δ / 3 < Metric.infDist (u n) B ∧ Metric.infDist (u n) B < 2 * δ / 3 := by
    rw [Filter.frequently_atTop]
    exact hcross
  let D : Set X := {x | x ∈ C ∧ δ / 3 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ 2 * δ / 3}
  have hDclosed : IsClosed D := by
    refine hC.isClosed.inter ?_
    exact (isClosed_le continuous_const (Metric.continuous_infDist_pt B)).inter
      (isClosed_le (Metric.continuous_infDist_pt B) continuous_const)
  have hDcompact : IsCompact D := hC.of_isClosed_subset hDclosed (by
    intro x hx
    exact hx.1)
  have hfreqD : ∃ᶠ n in atTop, u n ∈ D := by
    refine hfreq.mono ?_
    intro n hn
    exact ⟨huC n, le_of_lt hn.1, le_of_lt hn.2⟩
  obtain ⟨z, hzD, hzcluster⟩ := hDcompact.exists_mapClusterPt_of_frequently hfreqD
  have hzS : z ∈ S := hzcluster
  have hznotV : z ∉ V := by
    intro hzV
    have hznotB : z ∉ B := by
      have hposB : 0 < Metric.infDist z B := by
        linarith [hzD.2.1]
      exact ((hBclosed.notMem_iff_infDist_pos hBne_keep).2 hposB)
    exact hznotB ⟨hzS, hzV⟩
  have hzA : z ∈ A := by
    have hzU : z ∈ U := by
      rcases hSUV hzS with hzU | hzV
      · exact hzU
      · exact (hznotV hzV).elim
    exact ⟨hzS, hzU⟩
  have hz_gap : δ ≤ Metric.infDist z B := hδlower z hzA
  have hz_upper : Metric.infDist z B ≤ 2 * δ / 3 := hzD.2.2
  linarith

/-- If all terms of a sequence lie in a compact set `C` and successive distances tend to
zero, the cluster points of the sequence lying in `C` form a connected set. -/
public theorem IsCompact.isConnected_setOf_mem_and_mapClusterPt_of_tendsto_dist_succ
    {C : Set X} {u : ℕ → X} (hC : IsCompact C) (huC : ∀ n, u n ∈ C)
    (hstep : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0)) :
    IsConnected {x | x ∈ C ∧ MapClusterPt x atTop u} := by
  have hcluster :
      {x | x ∈ C ∧ MapClusterPt x atTop u} = {x | MapClusterPt x atTop u} := by
    ext x
    constructor
    · intro hx
      exact hx.2
    · intro hx
      exact ⟨IsClosed.mem_of_mapClusterPt hC.isClosed hx (Filter.Eventually.of_forall huC), hx⟩
  rw [hcluster]
  exact hC.isConnected_setOf_mapClusterPt_of_tendsto_dist_succ huC hstep

end

/-- For a bounded sequence `x` in a finite-dimensional real inner-product space, if
`x n - x (n + 1)` tends to zero, the set of cluster points of `x` is compact and connected. -/
public theorem Bornology.IsBounded.isCompact_isConnected_clusterSet_of_tendsto_sub_succ
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [FiniteDimensional ℝ 𝓗]
    (x : ℕ → 𝓗) (hbounded : Bornology.IsBounded (Set.range x))
    (hstep : Tendsto (fun n ↦ x n - x (n + 1)) atTop (𝓝 0)) :
    IsCompact {y | MapClusterPt y atTop x} ∧ IsConnected {y | MapClusterPt y atTop x} := by
  let K : Set 𝓗 := closure (Set.range x)
  have hKcompact : IsCompact K := by
    simpa [K] using hbounded.isCompact_closure
  have hseq_in_K : ∀ n, x n ∈ K := fun n ↦ subset_closure ⟨n, rfl⟩
  have hclosed : IsClosed {y | MapClusterPt y atTop x} := by
    simpa [MapClusterPt] using
      (isClosed_setOfPred_clusterPt : IsClosed {y | ClusterPt y (map x atTop)})
  have hsubset : {y | MapClusterPt y atTop x} ⊆ K := by
    intro y hy
    exact IsClosed.mem_of_mapClusterPt isClosed_closure hy
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩)
  have hcompact : IsCompact {y | MapClusterPt y atTop x} :=
    hKcompact.of_isClosed_subset hclosed hsubset
  have hconnected : IsConnected {y | MapClusterPt y atTop x} := by
    refine IsCompact.isConnected_setOf_mapClusterPt_of_tendsto_dist_succ hKcompact hseq_in_K ?_
    simpa [dist_eq_norm] using hstep.norm
  exact ⟨hcompact, hconnected⟩

/-- A bounded sequence with vanishing successive distances has a connected cluster
set in any proper metric space. The statement is independent of optimization,
linear structure, and the particular norm chosen on a product. -/
public theorem Bornology.IsBounded.isConnected_clusterSet_of_tendsto_dist_succ
    {X : Type*} [MetricSpace X] [ProperSpace X] {u : ℕ → X}
    (hb : IsBounded (range u))
    (hstep : Tendsto (fun n => dist (u (n+1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  let K : Set X := {x | MapClusterPt x atTop u}
  have hclosed : IsClosed K := isClosed_setOfPred_clusterPt
  have hC : IsCompact (closure (range u)) := hb.isCompact_closure
  have hmem : ∀ᶠ n in atTop, u n ∈ closure (range u) :=
    Eventually.of_forall (fun n => subset_closure (mem_range_self n))
  have hKsub : K ⊆ closure (range u) := by
    intro x hx
    exact isClosed_closure.mem_of_mapClusterPt hx hmem
  have hK : IsCompact K := hC.of_isClosed_subset hclosed hKsub
  have hne : K.Nonempty := by
    obtain ⟨x,_,hx⟩ := hC.exists_mapClusterPt_of_frequently hmem.frequently
    exact ⟨x,hx⟩
  have ht : Tendsto u atTop (𝓝ˢ K) :=
    hC.tendsto_nhdsSet_of_mapClusterPt hmem (fun x _ hx => hx)
  refine ⟨hne, ?_⟩
  rw [isPreconnected_closed_iff]
  by_contra hn
  push Not at hn
  obtain ⟨a,b,ha,hb,hcover,hna,hnb,hdisj⟩ := hn
  let A := K ∩ a
  let B := K ∩ b
  have hA : IsClosed A := hclosed.inter ha
  have hB : IsClosed B := hclosed.inter hb
  have hAB : Disjoint A B := by
    rw [Set.disjoint_iff_inter_eq_empty]
    simpa only [A,B,←inter_inter_distrib_left] using hdisj
  obtain ⟨w,hwA,hwB,_⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  have hopen : IsOpen {x | w x < (1/4:ℝ) ∨ (3/4:ℝ) < w x} :=
    (isOpen_lt w.continuous continuous_const).union (isOpen_lt continuous_const w.continuous)
  have hUV : ∀ᶠ n in atTop, w (u n) < (1/4:ℝ) ∨ (3/4:ℝ) < w (u n) := by
    apply ht (hopen.mem_nhdsSet.mpr ?_)
    intro x hx
    rcases hcover hx with hxa | hxb
    · left; rw [hwA ⟨hx,hxa⟩]; norm_num
    · right; rw [hwB ⟨hx,hxb⟩]; norm_num
  have huc := hC.uniformContinuousOn_of_continuous w.continuous.continuousOn
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuousOn_iff.mp huc (1/2) (by norm_num)
  have hsmall : ∀ᶠ n in atTop, |w (u (n+1))-w (u n)| < (1/2:ℝ) := by
    filter_upwards [hstep.eventually (eventually_lt_nhds hδ)] with n hn
    have hh := hbound (u (n+1)) (subset_closure (mem_range_self (n+1)))
      (u n) (subset_closure (mem_range_self n)) hn
    simpa only [Real.dist_eq] using hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hUV.and hsmall)
  have hsides : (∀ n ≥ N, w (u n) < (1/4:ℝ)) ∨ (∀ n ≥ N, (3/4:ℝ) < w (u n)) := by
    rcases (hN N le_rfl).1 with hleft | hright
    · left
      have hi : ∀ k, w (u (N+k)) < (1/4:ℝ) := by
        intro k; induction k with
        | zero => simpa using hleft
        | succ k ih =>
          rcases (hN (N+k+1) (by omega)).1 with hl | hr
          · exact hl
          · have hh := (abs_lt.mp (hN (N+k) (by omega)).2).2
            norm_num only [Nat.succ_eq_add_one] at *
            linarith
      intro n hn; simpa only [Nat.add_sub_of_le hn] using hi (n-N)
    · right
      have hi : ∀ k, (3/4:ℝ) < w (u (N+k)) := by
        intro k; induction k with
        | zero => simpa using hright
        | succ k ih =>
          rcases (hN (N+k+1) (by omega)).1 with hl | hr
          · have hh := (abs_lt.mp (hN (N+k) (by omega)).2).1
            norm_num only [Nat.succ_eq_add_one] at *
            linarith
          · exact hr
      intro n hn; simpa only [Nat.add_sub_of_le hn] using hi (n-N)
  rcases hsides with hl | hr
  · obtain ⟨x,hxK,hxb⟩ := hnb
    obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hxK
    have hlim := (w.continuous.tendsto x).comp hconv
    have hle : w x ≤ (1/4:ℝ) := le_of_tendsto hlim (by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with n hn
      exact (hl _ hn).le)
    rw [hwB ⟨hxK,hxb⟩] at hle
    norm_num at hle
  · obtain ⟨x,hxK,hxa⟩ := hna
    obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hxK
    have hlim := (w.continuous.tendsto x).comp hconv
    have hle : (3/4:ℝ) ≤ w x := ge_of_tendsto hlim (by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with n hn
      exact (hr _ hn).le)
    rw [hwA ⟨hxK,hxa⟩] at hle
    norm_num at hle

universe u

variable (X : Type u) [PseudoMetricSpace X]

/-- A sequence in a metric space `(X, d)` is a function
`x : ℕ → X`, written `xₙ` for its terms and `{xₙ}` for the whole sequence. It is
bounded if there exists `p ∈ X` and `B ∈ ℝ` such that `dist p (xₙ) ≤ B` for all
`n`. Equivalently, the image set `{xₙ : n ∈ ℕ}` is bounded. A subsequence of
`{xₙ}` is any sequence of the form `{x_{n_k}}` where `n_{k+1} > n_k` for all
`k`. -/
@[expose] public def MetricSequence (X : Type u) : Type u :=
  ℕ → X

variable {X}

/-- A sequence is bounded when all of its terms lie in a ball of finite radius
around some point of the space. -/
public def MetricBoundedSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ n, dist p (x n) ≤ B

/-- A bounded sequence's range lies in a closed ball. -/
public lemma range_subset_closedBall_of_boundedSequence (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x →
      ∃ p B, Set.range x ⊆ Metric.closedBall p B := by
  rintro ⟨p, B, hB⟩
  refine ⟨p, B, ?_⟩
  intro y hy
  rcases hy with ⟨n, rfl⟩
  exact (Metric.mem_closedBall).2 (by simpa [dist_comm] using hB n)

/-- A bounded range yields a pointwise distance bound for the sequence. -/
public lemma metricBoundedSequence_of_isBounded_range (x : MetricSequence X) :
    Bornology.IsBounded (Set.range x) → MetricBoundedSequence (X := X) x := by
  intro h
  obtain ⟨B, hB⟩ := h.subset_closedBall (x 0)
  refine ⟨x 0, B, ?_⟩
  intro n
  have hx : x n ∈ Set.range x := ⟨n, rfl⟩
  have hx' : x n ∈ Metric.closedBall (x 0) B := hB hx
  exact (Metric.mem_closedBall').1 hx'

/-- Boundedness of a sequence is equivalent to boundedness of its range in the bornology of the metric space. -/
public theorem metricBoundedSequence_iff_isBounded_range (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x ↔ Bornology.IsBounded (Set.range x) := by
  constructor
  · intro hx
    obtain ⟨p, B, hsub⟩ := range_subset_closedBall_of_boundedSequence (X := X) x hx
    exact (Metric.isBounded_closedBall (x := p) (r := B)).subset hsub
  · intro hx
    exact metricBoundedSequence_of_isBounded_range (X := X) x hx

/-- A subsequence of `x` is obtained by precomposing with a strictly increasing
map of indices. -/
public def IsMetricSubsequence (y x : MetricSequence X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, y k = x (n k)

/-- A sequence `{xₙ}` in a metric space converges to a point
`p` if for every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) p < ε` for
all `n ≥ M`. In this case `p` is a limit of the sequence. -/
public def MetricConvergesTo (x : MetricSequence X) (p : X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → dist (x n) p < ε

/-- A sequence is convergent when it has a (not necessarily unique) limit. -/
public def MetricConvergentSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, MetricConvergesTo (X := X) x p

/-- The epsilon definition of convergence is equivalent to filter convergence of sequences. -/
public theorem metricConvergesTo_iff_tendsto (x : MetricSequence X) (p : X) :
    MetricConvergesTo (X := X) x p ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  simpa [MetricConvergesTo] using (Metric.tendsto_atTop (u := x) (a := p)).symm

/-- A sequence is divergent when it does not converge. -/
public def MetricDivergentSequence (x : MetricSequence X) : Prop :=
  ¬ MetricConvergentSequence (X := X) x

/-- A convergent sequence in a metric space has a unique
limit. -/
public theorem metricConvergentSequence_limit_unique {X : Type u} [MetricSpace X]
    {x : MetricSequence X} {p q : X} (hp : MetricConvergesTo (X := X) x p)
    (hq : MetricConvergesTo (X := X) x q) : p = q := by
  classical
  have hε : ∀ ε > 0, dist p q < ε := by
    intro ε hεpos
    obtain ⟨M1, hM1⟩ := hp (ε / 2) (by have h := half_pos hεpos; linarith)
    obtain ⟨M2, hM2⟩ := hq (ε / 2) (by have h := half_pos hεpos; linarith)
    let n := Nat.max M1 M2
    have hx1 : dist p (x n) < ε / 2 := by
      have hx := hM1 (n := n) (Nat.le_max_left _ _)
      simpa [n, dist_comm] using hx
    have hx2 : dist (x n) q < ε / 2 := by
      have hx := hM2 (n := n) (Nat.le_max_right _ _)
      simpa [n] using hx
    have htriangle :
        dist p q ≤ dist p (x n) + dist (x n) q := by
      have := dist_triangle (x := p) (y := x n) (z := q)
      simpa [n] using this
    have hsum : dist p (x n) + dist (x n) q < ε := by
      have hlt : dist p (x n) + dist (x n) q < ε / 2 + ε / 2 :=
        add_lt_add hx1 hx2
      have hadd : ε / 2 + ε / 2 = ε := by ring
      simpa [hadd] using hlt
    exact lt_of_le_of_lt htriangle hsum
  have hzero : dist p q = 0 := by
    by_contra hne
    have hpos : 0 < dist p q := lt_of_le_of_ne (dist_nonneg) (by simpa [eq_comm] using hne)
    have hlt := hε (dist p q / 2) (by have h := half_pos hpos; linarith)
    linarith
  exact dist_eq_zero.mp hzero

/-- A convergent sequence in a metric space is bounded. -/
public theorem metricConvergentSequence_bounded {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} (hx : MetricConvergentSequence (X := X) x) :
    MetricBoundedSequence (X := X) x := by
  classical
  rcases hx with ⟨p, hp⟩
  obtain ⟨M, hM⟩ := hp 1 (by exact one_pos)
  let s : Finset ℝ := (Finset.range (M + 1)).image (fun n => dist p (x n))
  have hs : s.Nonempty := by
    refine ⟨dist p (x 0), ?_⟩
    refine (Finset.mem_image).2 ?_
    refine ⟨0, ?_, rfl⟩
    exact (Finset.mem_range).2 (Nat.succ_pos M)
  -- Helper: distances in the initial segment are bounded by the finite max.
  have hinit : ∀ {n}, n < M → dist p (x n) ≤ s.max' hs := by
    intro n hn
    have hmem : dist p (x n) ∈ s := by
      refine (Finset.mem_image).2 ?_
      refine ⟨n, ?_, rfl⟩
      exact (Finset.mem_range).2 (Nat.lt_succ_of_lt hn)
    have hle' :
        dist p (x n) ≤ s.max' ⟨dist p (x n), hmem⟩ :=
      Finset.le_max' (s := s) (x := dist p (x n)) hmem
    have hproof : (⟨dist p (x n), hmem⟩ : s.Nonempty) = hs := by
      apply Subsingleton.elim
    simpa [hproof] using hle'
  -- Helper: the tail is bounded by 1 via convergence.
  have htail : ∀ {n}, M ≤ n → dist p (x n) ≤ 1 := by
    intro n hn
    have hlt : dist (x n) p < 1 := hM hn
    have hle : dist (x n) p ≤ 1 := le_of_lt hlt
    simpa [dist_comm] using hle
  refine ⟨p, max 1 (s.max' hs), ?_⟩
  intro n
  by_cases hn : n < M
  · have hle : dist p (x n) ≤ s.max' hs := hinit hn
    exact le_trans hle (le_max_right _ _)
  · have hle : dist p (x n) ≤ 1 := htail (le_of_not_gt hn)
    exact le_trans hle (le_max_left _ _)

/-- Nonnegative reals have distance to zero equal to themselves. -/
public lemma real_dist_eq_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) : dist r 0 = r := by
  simp [abs_of_nonneg hr]

/-- Distances to a limit point converge to zero. -/
public lemma metricConvergesTo_dist_to_zero {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p) :
    MetricConvergesTo (X := ℝ) (fun n => dist (x n) p) 0 := by
  intro ε hεpos
  obtain ⟨M, hM⟩ := hx ε hεpos
  refine ⟨M, ?_⟩
  intro n hn
  have hlt : dist (x n) p < ε := hM hn
  have hnonneg : 0 ≤ dist (x n) p := by
    exact dist_nonneg
  simpa [real_dist_eq_self_of_nonneg hnonneg] using hlt

/-- A distance bound by a sequence tending to zero forces convergence. -/
public lemma metricConvergesTo_of_dist_le_of_tendsto {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {a : ℕ → ℝ} (ha : ∀ n, dist (x n) p ≤ a n)
    (hat : Filter.Tendsto a Filter.atTop (nhds (0 : ℝ))) :
    MetricConvergesTo (X := X) x p := by
  have ha0 : MetricConvergesTo (X := ℝ) a 0 :=
    (metricConvergesTo_iff_tendsto (X := ℝ) a 0).2 hat
  intro ε hεpos
  obtain ⟨M, hM⟩ := ha0 ε hεpos
  refine ⟨M, ?_⟩
  intro n hn
  have hle : dist (x n) p ≤ a n := ha n
  have hnonneg : 0 ≤ a n := by
    have hnonneg' : 0 ≤ dist (x n) p := by
      exact dist_nonneg
    exact le_trans hnonneg' hle
  have hlt : dist (a n) 0 < ε := hM hn
  have hlt' : a n < ε := by
    simpa [real_dist_eq_self_of_nonneg hnonneg] using hlt
  exact lt_of_le_of_lt hle hlt'

/-- A sequence in a metric space converges to `p` if and
only if there is a real sequence controlling the distances to `p` that itself
tends to zero. -/
public theorem metricConvergesTo_iff_exists_distance_bound {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∃ a : ℕ → ℝ, (∀ n, dist (x n) p ≤ a n) ∧
        Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  constructor
  · intro hx
    refine ⟨fun n => dist (x n) p, ?_, ?_⟩
    · intro n
      exact le_rfl
    · have hx' :
        MetricConvergesTo (X := ℝ) (fun n => dist (x n) p) 0 :=
        metricConvergesTo_dist_to_zero (X := X) (x := x) (p := p) hx
      exact (metricConvergesTo_iff_tendsto (X := ℝ) (fun n => dist (x n) p) 0).1 hx'
  · rintro ⟨a, ha, hat⟩
    exact metricConvergesTo_of_dist_le_of_tendsto (X := X) (x := x) (p := p) ha hat

/-- (i) A subsequence of a sequence converging to `p`
also converges to `p`. (ii) If some tail of a sequence converges to `p`, then
the original sequence converges to `p`. -/
public theorem metricConvergesTo_subsequence {X : Type u} [PseudoMetricSpace X]
    {x y : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p)
    (hy : IsMetricSubsequence (X := X) y x) :
    MetricConvergesTo (X := X) y p := by
  rcases hy with ⟨n, hnmono, hyx⟩
  intro ε hεpos
  obtain ⟨M, hM⟩ := hx ε hεpos
  refine ⟨M, ?_⟩
  intro k hk
  have hkn : M ≤ n k := le_trans hk (StrictMono.le_apply hnmono)
  have hdist : dist (x (n k)) p < ε := hM hkn
  simpa [hyx k] using hdist

/-- Convergence of a shifted tail of a sequence implies convergence of the whole sequence. -/
public theorem metricConvergesTo_of_tail {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {K : ℕ}
    (hx : MetricConvergesTo (X := X) (fun n => x (n + K.succ)) p) :
    MetricConvergesTo (X := X) x p := by
  intro ε hεpos
  obtain ⟨M, hM⟩ := hx ε hεpos
  refine ⟨M + K.succ, ?_⟩
  intro n hn
  have hkn : K.succ ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hle : M ≤ n - K.succ := by
    have h' : M + K.succ ≤ n - K.succ + K.succ := by
      simpa [Nat.sub_add_cancel hkn] using hn
    exact Nat.le_of_add_le_add_right h'
  have hdist : dist (x ((n - K.succ) + K.succ)) p < ε := hM hle
  simpa [Nat.sub_add_cancel hkn] using hdist

/-- The distance between evaluations of two continuous functions is controlled
by their supremum distance. -/
public lemma dist_eval_le_sup {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    dist (h x) (k x) ≤ dist h k := by
  have hle := ContinuousMap.norm_coe_le_norm (f := h - k) x
  simpa [dist_eq_norm, sub_eq_add_neg] using hle

/-- A uniform pointwise bound on two continuous functions gives a bound on
their supremum distance. -/
public lemma sup_norm_le_of_pointwise {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) {ε : ℝ}
    (hε : 0 ≤ ε) (hpoint : ∀ x : Set.Icc a b, dist (h x) (k x) ≤ ε) :
    dist h k ≤ ε := by
  have hpoint' : ∀ x : Set.Icc a b, ‖(h - k) x‖ ≤ ε := by
    intro x
    simpa [dist_eq_norm, sub_eq_add_neg] using hpoint x
  have hnorm : ‖h - k‖ ≤ ε :=
    (ContinuousMap.norm_le (f := h - k) hε).2 hpoint'
  simpa [dist_eq_norm] using hnorm

/-- For continuous real-valued functions on a closed interval
`[a, b]` endowed with the uniform (supremum) norm, convergence of a sequence in
the metric space sense is the same as uniform convergence. -/
public theorem uniformConvergence_iff_convergesInSupMetric {a b : ℝ}
    (f : MetricSequence C(Set.Icc a b, ℝ)) (g : C(Set.Icc a b, ℝ)) :
    (∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → ∀ x : Set.Icc a b,
      dist (f n x) (g x) < ε) ↔
      MetricConvergesTo (X := C(Set.Icc a b, ℝ)) f g := by
  constructor
  · intro h ε hεpos
    obtain ⟨M, hM⟩ := h (ε / 2) (half_pos hεpos)
    refine ⟨M, ?_⟩
    intro n hn
    have hpoint :
        ∀ x : Set.Icc a b, dist (f n x) (g x) ≤ ε / 2 := by
      intro x
      have hx := hM (n := n) hn x
      exact le_of_lt hx
    have hdist : dist (f n) g ≤ ε / 2 :=
      sup_norm_le_of_pointwise (h := f n) (k := g)
        (le_of_lt (half_pos hεpos)) hpoint
    have hhalf : ε / 2 < ε := half_lt_self hεpos
    exact lt_of_le_of_lt hdist hhalf
  · intro h ε hεpos
    obtain ⟨M, hM⟩ := h ε hεpos
    refine ⟨M, ?_⟩
    intro n hn x
    have hdist : dist (f n) g < ε := hM (n := n) hn
    have hle : dist (f n x) (g x) ≤ dist (f n) g :=
      dist_eval_le_sup (h := f n) (k := g) x
    exact lt_of_le_of_lt hle hdist

/-- A sequence in Euclidean space `ℝⁿ` converges if and
only if each coordinate sequence converges, and the limit vector has the
coordinatewise limits. -/
public theorem metricConvergesTo_euclidean_iff_coordinates {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n)) :
    MetricConvergesTo (X := EuclideanSpace ℝ (Fin n)) x l ↔
      ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) := by
  classical
  let hHomeo :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  constructor
  · intro hx k
    have hx' :
        Filter.Tendsto x Filter.atTop (nhds l) :=
      (metricConvergesTo_iff_tendsto (X := EuclideanSpace ℝ (Fin n)) x l).1 hx
    have hxfun :
        Filter.Tendsto (fun m => hHomeo (x m)) Filter.atTop (nhds (hHomeo l)) :=
      (hHomeo.continuous.continuousAt.tendsto.comp hx')
    have hcoordfun :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => hHomeo (x m) k) Filter.atTop
            (nhds ((hHomeo l) k)) :=
      (tendsto_pi_nhds).1 hxfun
    have hcoord :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => x m k) Filter.atTop (nhds (l k)) :=
      fun k => by
        simpa [hHomeo, EuclideanSpace, PiLp.homeomorph] using hcoordfun k
    exact
      (metricConvergesTo_iff_tendsto (X := ℝ) (fun m => x m k) (l k)).2 (hcoord k)
  · intro h
    have hcoord :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => x m k) Filter.atTop (nhds (l k)) :=
      fun k =>
        (metricConvergesTo_iff_tendsto (X := ℝ) (fun m => x m k) (l k)).1 (h k)
    have hxfun :
        Filter.Tendsto (fun m => hHomeo (x m)) Filter.atTop (nhds (hHomeo l)) :=
      (tendsto_pi_nhds).2 (by
        intro k
        simpa [hHomeo, EuclideanSpace, PiLp.homeomorph] using hcoord k)
    have hx : Filter.Tendsto x Filter.atTop (nhds l) := by
      have := (hHomeo.symm.continuous.continuousAt.tendsto.comp hxfun)
      simpa [Function.comp_def, hHomeo, EuclideanSpace, PiLp.homeomorph] using this
    exact
      (metricConvergesTo_iff_tendsto (X := EuclideanSpace ℝ (Fin n)) x l).2 hx

/-- A sequence in `ℝⁿ` converges exactly when every coordinate sequence
converges. In this case the limit is the vector of the coordinate limits. -/
public theorem convergent_euclidean_iff_coordinates {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n))) :
    MetricConvergentSequence (X := EuclideanSpace ℝ (Fin n)) x ↔
      ∀ k : Fin n, MetricConvergentSequence (X := ℝ) (fun m => x m k) := by
  constructor
  · intro hx k
    rcases hx with ⟨l, hl⟩
    have hcoord :
        ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) :=
      (metricConvergesTo_euclidean_iff_coordinates (x := x) (l := l)).1 hl
    exact ⟨l k, hcoord k⟩
  · intro hx
    classical
    let l : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv (2 : ENNReal) (Fin n → ℝ)).symm
        (fun k => Classical.choose (hx k))
    have hcoord :
        ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) :=
      by
        intro k
        simpa [l] using Classical.choose_spec (hx k)
    refine ⟨l, ?_⟩
    exact
      (metricConvergesTo_euclidean_iff_coordinates (x := x) (l := l)).2 hcoord

/-- Convergence of complex numbers is equivalent to convergence of the
real and imaginary parts. -/
public lemma tendsto_complex_iff_real_im (z : MetricSequence ℂ) (x y : ℝ) :
    Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) ↔
      Filter.Tendsto (fun n => (z n).re) Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun n => (z n).im) Filter.atTop (nhds y) := by
  constructor
  · intro hz
    have hz' :
        Filter.Tendsto (fun n => Complex.equivRealProdCLM (z n))
          Filter.atTop (nhds (Complex.equivRealProdCLM (x + y * Complex.I))) :=
      (Complex.equivRealProdCLM.continuous.tendsto (x + y * Complex.I)).comp hz
    have hprod :=
      (Prod.tendsto_iff
        (seq := fun n => Complex.equivRealProdCLM (z n))
        (f := Filter.atTop)
        (p := Complex.equivRealProdCLM (x + y * Complex.I))).mp hz'
    constructor
    · simpa using hprod.1
    · simpa using hprod.2
  · rintro ⟨hre, him⟩
    have hprod :
        Filter.Tendsto (fun n => Complex.equivRealProdCLM (z n))
          Filter.atTop (nhds (x, y)) :=
      (Prod.tendsto_iff
        (seq := fun n => Complex.equivRealProdCLM (z n))
        (f := Filter.atTop)
        (p := (x, y))).mpr ⟨hre, him⟩
    have hz :
        Filter.Tendsto (fun n => Complex.equivRealProdCLM.symm
          (Complex.equivRealProdCLM (z n))) Filter.atTop
          (nhds (Complex.equivRealProdCLM.symm (x, y))) :=
      (Complex.equivRealProdCLM.symm.continuous.tendsto (x, y)).comp hprod
    simpa [Complex.equivRealProdCLM_symm_apply] using hz

/-- In the complex plane viewed as `ℝ²`, a sequence
`zₙ = xₙ + i yₙ` converges to `x + i y` if and only if the real parts converge
to `x` and the imaginary parts converge to `y`. -/
public theorem metricConvergesTo_complex_iff_re_im (z : MetricSequence ℂ) (x y : ℝ) :
    MetricConvergesTo (X := ℂ) z (x + y * Complex.I) ↔
      MetricConvergesTo (X := ℝ) (fun n => (z n).re) x ∧
        MetricConvergesTo (X := ℝ) (fun n => (z n).im) y := by
  constructor
  · intro hz
    have ht :
        Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) :=
      (metricConvergesTo_iff_tendsto (X := ℂ) z (x + y * Complex.I)).1 hz
    have hproj := (tendsto_complex_iff_real_im (z := z) x y).1 ht
    constructor
    · exact
        (metricConvergesTo_iff_tendsto (X := ℝ) (fun n => (z n).re) x).2 hproj.1
    · exact
        (metricConvergesTo_iff_tendsto (X := ℝ) (fun n => (z n).im) y).2 hproj.2
  · rintro ⟨hre, him⟩
    have hre' :
        Filter.Tendsto (fun n => (z n).re) Filter.atTop (nhds x) :=
      (metricConvergesTo_iff_tendsto (X := ℝ) (fun n => (z n).re) x).1 hre
    have him' :
        Filter.Tendsto (fun n => (z n).im) Filter.atTop (nhds y) :=
      (metricConvergesTo_iff_tendsto (X := ℝ) (fun n => (z n).im) y).1 him
    have ht :
        Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) :=
      (tendsto_complex_iff_real_im (z := z) x y).2 ⟨hre', him'⟩
    exact (metricConvergesTo_iff_tendsto (X := ℂ) z (x + y * Complex.I)).2 ht

/-- A sequence converging to a point is eventually contained in every open neighborhood of that point. -/
public lemma metricConvergesTo_eventually_mem_open {x : MetricSequence X} {p : X} {U : Set X}
    (hx : MetricConvergesTo (X := X) x p) (hUopen : IsOpen U) (hpU : p ∈ U) :
    ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  have ht : Filter.Tendsto x Filter.atTop (nhds p) :=
    (metricConvergesTo_iff_tendsto (X := X) x p).1 hx
  have hmem : U ∈ nhds p := hUopen.mem_nhds hpU
  have hEV : Filter.Eventually (fun n => x n ∈ U) Filter.atTop :=
    ht.eventually hmem
  rcases Filter.eventually_atTop.1 hEV with ⟨M, hM⟩
  exact ⟨M, by intro n hn; exact hM n hn⟩

/-- Eventual membership in every open neighborhood characterizes filter convergence. -/
public lemma tendsto_of_eventually_mem_open {x : MetricSequence X} {p : X}
    (hx : ∀ {U : Set X}, IsOpen U → p ∈ U →
      ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U) :
    Filter.Tendsto x Filter.atTop (nhds p) := by
  refine Filter.tendsto_def.2 ?_
  intro s hs
  rcases mem_nhds_iff.1 hs with ⟨U, hUsubset, hUopen, hpU⟩
  obtain ⟨M, hM⟩ := hx hUopen hpU
  refine Filter.eventually_atTop.2 ?_
  refine ⟨M, ?_⟩
  intro n hn
  exact hUsubset (hM hn)

/-- A sequence in a metric space converges to `p` exactly
when eventually all of its terms lie in every open neighborhood of `p`. -/
public theorem metricConvergesTo_iff_eventually_mem_nhds {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∀ {U : Set X}, IsOpen U → p ∈ U →
        ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  constructor
  · intro hx U hUopen hpU
    exact
      metricConvergesTo_eventually_mem_open (X := X) (x := x) (p := p)
        (U := U) hx hUopen hpU
  · intro hx
    have ht : Filter.Tendsto x Filter.atTop (nhds p) :=
      tendsto_of_eventually_mem_open (X := X) (x := x) (p := p) hx
    exact (metricConvergesTo_iff_tendsto (X := X) x p).2 ht

/-- In a metric space, a closed set contains the limit of
a convergent sequence of its points. -/
public theorem mem_closed_of_converges {X : Type u} [PseudoMetricSpace X] {E : Set X}
    (hE : IsClosed E) {x : MetricSequence X} (hx : ∀ n, x n ∈ E) {p : X}
    (hxlim : MetricConvergesTo (X := X) x p) : p ∈ E := by
  classical
  by_contra hp
  have hOpen : IsOpen (Eᶜ) := hE.isOpen_compl
  rcases
      metricConvergesTo_eventually_mem_open (X := X) (x := x) (p := p) (U := Eᶜ)
        hxlim hOpen (by simpa using hp) with
    ⟨M, hM⟩
  have hxc : x M ∉ E := by
    have h := hM (n := M) le_rfl
    simpa using h
  exact hxc (hx M)

/-- A point lies in the closure of a set in a metric space
exactly when it is the limit of a sequence of points from that set. -/
public theorem mem_closure_iff_metricConvergesTo_seq {X : Type u} [PseudoMetricSpace X]
    {A : Set X} {p : X} :
    p ∈ closure A ↔ ∃ x : MetricSequence X,
      (∀ n, x n ∈ A) ∧ MetricConvergesTo (X := X) x p := by
  constructor
  · intro hp
    classical
    -- choose a point in `A` within distance `1/(n+1)` of `p` for each `n`
    have hx :
        ∀ n : ℕ, ∃ y : X, y ∈ A ∧ dist y p < (1 : ℝ) / (n.succ : ℝ) := by
      intro n
      have hpos : 0 < (1 : ℝ) / (n.succ : ℝ) :=
        one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
      rcases (Metric.mem_closure_iff.mp hp) ((1 : ℝ) / (n.succ : ℝ)) hpos with
        ⟨y, hyA, hylt⟩
      exact ⟨y, hyA, by simpa [dist_comm] using hylt⟩
    choose x hxA hxlt using hx
    -- the distance bound forces convergence to `p`
    have hxlim : MetricConvergesTo (X := X) x p := by
      intro ε hεpos
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hεpos
      refine ⟨M, ?_⟩
      intro n hn
      have hle : (1 : ℝ) / (n.succ : ℝ) ≤ (1 : ℝ) / (M.succ : ℝ) := by
        have hle_nat : M.succ ≤ n.succ := Nat.succ_le_succ hn
        have hpos : (0 : ℝ) < (M.succ : ℝ) := by exact_mod_cast Nat.succ_pos M
        have hle' : (M.succ : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast hle_nat
        exact one_div_le_one_div_of_le hpos hle'
      have hlt : dist (x n) p < (1 : ℝ) / (M.succ : ℝ) :=
        lt_of_lt_of_le (hxlt n) hle
      have hM' : (1 : ℝ) / (M.succ : ℝ) < ε := by
        simpa [Nat.succ_eq_add_one] using hM
      exact lt_trans hlt hM'
    exact ⟨x, hxA, hxlim⟩
  · rintro ⟨x, hxA, hxlim⟩
    have hxclosure : ∀ n, x n ∈ closure A := fun n => subset_closure (hxA n)
    have hclosed : IsClosed (closure A) := isClosed_closure
    exact
      mem_closed_of_converges (X := X) (E := closure A) hclosed hxclosure hxlim

