module

public import Mathlib.Topology.UrysohnsLemma
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.Positivity
public import ReasLib.Algebra.Order.Ring.Abs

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

/-- A bounded sequence with vanishing successive distances has a connected cluster
set in any proper metric space. The statement is independent of optimization,
linear structure, and the particular norm chosen on a product. -/
public theorem Bornology.IsBounded.isConnected_clusterSet_of_tendsto_dist_succ
    {X : Type*} [MetricSpace X] [ProperSpace X] {u : ℕ → X}
    (hb : IsBounded (range u))
    (hstep : Tendsto (fun n => dist (u (n+1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  let K : Set X := {x | MapClusterPt x atTop u}
  have hclosed : IsClosed K := isClosed_setOf_clusterPt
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
  push_neg at hn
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
