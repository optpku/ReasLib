/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.Analysis.SpecificLimits.Normed

public import Mathlib.Tactic.FieldSimp

/-!
# Real sequences and their limits

The epsilon definition of convergence agrees with filter convergence,
and boundedness agrees with boundedness of the range. The module covers
uniqueness and arithmetic of limits, the squeeze theorem, the Cauchy
criterion, and invariance under removing finitely many initial terms.

Bounded monotone sequences converge to the corresponding supremum or
infimum, and every bounded real sequence has a convergent subsequence.
For a sequence with nonzero terms, a limiting absolute successive ratio
below one forces convergence to zero, while a ratio above one forces
unboundedness.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2,
  Sections 2.1–2.3.
-/

@[expose] public section

/-- The real sequence of alternating signs has no real limit. -/
theorem Real.not_exists_tendsto_neg_one_pow :
    ¬ ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) Filter.atTop (nhds l) := by
  intro hconv
  rcases hconv with ⟨l, hl⟩
  have hlε : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |(-1 : ℝ) ^ n - l| < ε := by
    simpa only [Real.dist_eq] using (Metric.tendsto_atTop.1 hl)
  rcases hlε (1 / 2) (by norm_num) with ⟨M, hM⟩
  have h_even := hM (2 * M) (by nlinarith)
  have h_odd := hM (2 * M + 1) (by nlinarith)
  have h1 : |1 - l| < (1 / 2 : ℝ) := by
    simpa [pow_mul] using h_even
  have h2 : |-1 - l| < (1 / 2 : ℝ) := by
    simpa [pow_succ, pow_mul] using h_odd
  have hsum : (2 : ℝ) ≤ |1 - l| + |-1 - l| := by
    have hadd : |(1 - l) + (1 + l)| ≤ |1 - l| + |1 + l| := by
      simpa using (abs_add_le (1 - l) (1 + l))
    have hsum_eq : |(1 - l) + (1 + l)| = (2 : ℝ) := by
      have hinner : (1 - l) + (1 + l) = (2 : ℝ) := by ring
      have hstep : |(1 - l) + (1 + l)| = |(2 : ℝ)| := by
        simp [hinner]
      have habs : |(2 : ℝ)| = (2 : ℝ) := by norm_num
      exact hstep.trans habs
    have hrewrite : |1 + l| = |-1 - l| := by
      have hinner : -(1 + l) = -1 - l := by ring
      calc
        |1 + l| = |-(1 + l)| := by
          simpa using (abs_neg (1 + l)).symm
        _ = |-1 - l| := by
          simp [hinner]
    have : (2 : ℝ) ≤ |1 - l| + |1 + l| := by linarith
    simpa [hrewrite] using this
  have hlt : |1 - l| + |-1 - l| < (1 : ℝ) := by linarith
  linarith

/-- A real sequence that is monotone or antitone has bounded range exactly when it
converges to a real limit. -/
theorem Real.isBounded_range_iff_exists_tendsto_of_monotone_or_antitone
    {x : ℕ → ℝ} (hx : Monotone x ∨ Antitone x) :
    Bornology.IsBounded (Set.range x) ↔
      ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l) := by
  constructor
  · intro hB
    have hne : (Set.range x).Nonempty := ⟨x 0, ⟨0, rfl⟩⟩
    rcases hx with hmono | hanti
    · exact ⟨sSup (Set.range x),
        tendsto_atTop_isLUB hmono (Real.isLUB_sSup hne hB.bddAbove)⟩
    · exact ⟨sInf (Set.range x),
        tendsto_atTop_isGLB hanti (Real.isGLB_sInf hne hB.bddBelow)⟩
  · rintro ⟨l, hl⟩
    exact Metric.isBounded_range_of_tendsto x hl

/-- A nonempty bounded set of real numbers admits a monotone sequence tending to
its supremum and an antitone sequence tending to its infimum, both with terms in the set. -/
theorem Real.exists_monotone_sequences_tendsto_sSup_sInf {S : Set ℝ}
    (hS : S.Nonempty) (hbounded : Bornology.IsBounded S) :
    ∃ x y : ℕ → ℝ,
      (∀ n : ℕ, x n ∈ S) ∧ (∀ n : ℕ, y n ∈ S) ∧
        Monotone x ∧ Antitone y ∧
          Filter.Tendsto x Filter.atTop (nhds (sSup S)) ∧
            Filter.Tendsto y Filter.atTop (nhds (sInf S)) := by
  obtain ⟨x, hx_mono, hx_tendsto, hx_mem⟩ := exists_seq_tendsto_sSup hS hbounded.bddAbove
  obtain ⟨y, hy_anti, hy_tendsto, hy_mem⟩ := exists_seq_tendsto_sInf hS hbounded.bddBelow
  exact ⟨x, y, hx_mem, hy_mem, hx_mono, hy_anti, hx_tendsto, hy_tendsto⟩

/-- A real sequence is a function from the natural numbers to the real numbers. -/
abbrev RealSequence : Type := ℕ → ℝ

/-- A real sequence is bounded when the absolute values of its terms have a uniform upper bound. -/
def BoundedSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B

/-- A real sequence is bounded below when its terms have a uniform lower bound. -/
def BoundedBelowSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, B ≤ x n

/-- A real sequence is bounded above when its terms have a uniform upper bound. -/
def BoundedAboveSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, x n ≤ B

/-- A real sequence is bounded exactly when its range is bounded in `ℝ`. -/
lemma boundedSequence_iff_isBounded_range (x : RealSequence) :
    BoundedSequence x ↔ Bornology.IsBounded (Set.range x) := by
  simpa only [BoundedSequence, Real.norm_eq_abs, Set.forall_mem_range] using
    (isBounded_iff_forall_norm_le (s := Set.range x)).symm

/-- The terms of a Cauchy real sequence have a uniform bound in absolute value. -/
theorem Real.boundedSequence_of_cauchySeq {x : RealSequence} (hx : CauchySeq x) :
    BoundedSequence x :=
  (boundedSequence_iff_isBounded_range x).2 hx.isBounded_range

/-- A real sequence has an upper bound exactly when its range is bounded above. -/
lemma boundedAboveSequence_iff_bddAbove_range (x : RealSequence) :
    BoundedAboveSequence x ↔ BddAbove (Set.range x) := by
  simp only [BoundedAboveSequence, bddAbove_def, Set.forall_mem_range]

/-- A real sequence has a lower bound exactly when its range is bounded below. -/
lemma boundedBelowSequence_iff_bddBelow_range (x : RealSequence) :
    BoundedBelowSequence x ↔ BddBelow (Set.range x) := by
  simp only [BoundedBelowSequence, bddBelow_def, Set.forall_mem_range]

/-- A sequence converges to a real number when every positive tolerance eventually bounds its distance from that number. -/
def ConvergesTo (x : RealSequence) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |x n - l| < ε

/-- A real sequence is convergent when it converges to some real number. -/
def ConvergentSequence (x : RealSequence) : Prop :=
  ∃ l : ℝ, ConvergesTo x l

/-- The epsilon-bound definition of convergence agrees with convergence along `atTop`. -/
lemma convergesTo_iff_tendsto (x : RealSequence) (l : ℝ) :
    ConvergesTo x l ↔ Filter.Tendsto x Filter.atTop (nhds l) := by
  unfold ConvergesTo
  simpa [Real.dist_eq] using (Metric.tendsto_atTop (u := x) (a := l)).symm

/-- A real sequence is Cauchy exactly when it converges to a real limit, by completeness of `ℝ`. -/
theorem Real.cauchySeq_iff_convergentSequence (x : RealSequence) :
    CauchySeq x ↔ ConvergentSequence x := by
  constructor
  · intro hx
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hx
    exact ⟨l, (convergesTo_iff_tendsto x l).2 hl⟩
  · rintro ⟨l, hl⟩
    exact ((convergesTo_iff_tendsto x l).1 hl).cauchySeq

/-- Every constant real sequence converges to its constant value. -/
lemma constant_seq_converges (a : ℝ) :
    ConvergesTo (fun _ : ℕ => a) a := by
  exact (convergesTo_iff_tendsto _ _).2 tendsto_const_nhds

/-- The sequence of reciprocal positive natural successors converges to zero. -/
lemma inv_nat_converges_to_zero :
    ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 := by
  exact (convergesTo_iff_tendsto _ _).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Limits of a real sequence are unique. -/
lemma convergesTo_unique {x : RealSequence} {l l' : ℝ}
    (h₁ : ConvergesTo x l) (h₂ : ConvergesTo x l') : l = l' := by
  exact tendsto_nhds_unique ((convergesTo_iff_tendsto x l).1 h₁)
    ((convergesTo_iff_tendsto x l').1 h₂)

/-- Every convergent real sequence is bounded. -/
lemma convergentSequence_bounded {x : RealSequence}
    (hx : ConvergentSequence x) : BoundedSequence x := by
  rcases hx with ⟨l, hl⟩
  exact (boundedSequence_iff_isBounded_range x).2
    (Metric.isBounded_range_of_tendsto x ((convergesTo_iff_tendsto x l).1 hl))

/-- A real sequence is increasing when each term is at most its successor. -/
def MonotoneIncreasingSequence (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≤ x (n + 1)

/-- A real sequence is decreasing when each successor term is at most its predecessor. -/
def MonotoneDecreasingSequence (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≥ x (n + 1)

/-- A real sequence is monotone when it is increasing or decreasing. -/
def MonotoneSequence (x : RealSequence) : Prop :=
  MonotoneIncreasingSequence x ∨ MonotoneDecreasingSequence x

/-- Successor-step increase is equivalent to monotonicity on `ℕ`. -/
lemma monotoneIncreasingSequence_iff_monotone (x : RealSequence) :
    MonotoneIncreasingSequence x ↔ Monotone x := by
  constructor
  · intro hx
    exact monotone_nat_of_le_succ hx
  · intro hmono n
    exact hmono (Nat.le_succ n)

/-- Successor-step decrease is equivalent to antitonicity on `ℕ`. -/
lemma monotoneDecreasingSequence_iff_antitone (x : RealSequence) :
    MonotoneDecreasingSequence x ↔ Antitone x := by
  constructor
  · intro hx
    refine antitone_nat_of_succ_le ?_
    intro n
    simpa using hx n
  · intro hanti n
    simpa using hanti (Nat.le_succ n)

/-- A bounded increasing real sequence converges to the supremum of its range. -/
theorem monotoneIncreasingSequence_tendsto_sup {x : RealSequence}
    (hx : MonotoneIncreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sSup (Set.range x)) := by
  exact (convergesTo_iff_tendsto _ _).2
    (tendsto_atTop_isLUB ((monotoneIncreasingSequence_iff_monotone x).1 hx)
      (Real.isLUB_sSup ⟨x 0, ⟨0, rfl⟩⟩
        ((boundedSequence_iff_isBounded_range x).1 hB).bddAbove))

/-- A bounded decreasing real sequence converges to the infimum of its range. -/
theorem monotoneDecreasingSequence_tendsto_inf {x : RealSequence}
    (hx : MonotoneDecreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sInf (Set.range x)) := by
  exact (convergesTo_iff_tendsto _ _).2
    (tendsto_atTop_isGLB ((monotoneDecreasingSequence_iff_antitone x).1 hx)
      (Real.isGLB_sInf ⟨x 0, ⟨0, rfl⟩⟩
        ((boundedSequence_iff_isBounded_range x).1 hB).bddBelow))

/-- A monotone real sequence is bounded exactly when it is convergent. -/
theorem monotone_sequence_bounded_iff_convergent {x : RealSequence}
    (hx : MonotoneSequence x) :
    BoundedSequence x ↔ ConvergentSequence x := by
  have hmono : Monotone x ∨ Antitone x := by
    rcases hx with hinc | hdec
    · exact Or.inl ((monotoneIncreasingSequence_iff_monotone x).1 hinc)
    · exact Or.inr ((monotoneDecreasingSequence_iff_antitone x).1 hdec)
  calc
    BoundedSequence x ↔ Bornology.IsBounded (Set.range x) :=
      boundedSequence_iff_isBounded_range x
    _ ↔ ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l) :=
      Real.isBounded_range_iff_exists_tendsto_of_monotone_or_antitone hmono
    _ ↔ ConvergentSequence x := by
      simp only [ConvergentSequence, convergesTo_iff_tendsto]

/-- The tail of a sequence at `K` starts at index `K + 1`. -/
def sequenceTail (x : RealSequence) (K : ℕ) : RealSequence :=
  fun n : ℕ => x (n + (K + 1))

/-- Removing finitely many initial terms preserves the limit of a convergent sequence. -/
lemma convergesTo_tail_of_converges {x : RealSequence} {l : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) : ConvergesTo (sequenceTail x K) l := by
  apply (convergesTo_iff_tendsto _ _).2
  exact (Filter.tendsto_add_atTop_iff_nat (K + 1)).2
    ((convergesTo_iff_tendsto x l).1 hx)

/-- Convergence of a tail implies convergence of the whole sequence to the same limit. -/
lemma convergesTo_of_tail_converges {x : RealSequence} {l : ℝ} (K : ℕ)
    (hK : ConvergesTo (sequenceTail x K) l) : ConvergesTo x l := by
  apply (convergesTo_iff_tendsto _ _).2
  exact (Filter.tendsto_add_atTop_iff_nat (K + 1)).1
    ((convergesTo_iff_tendsto (sequenceTail x K) l).1 hK)

/-- A sequence converges exactly when every tail is convergent. -/
lemma convergentSequence_iff_all_tails_converge (x : RealSequence) :
    ConvergentSequence x ↔
      ∀ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  constructor
  · rintro ⟨l, hl⟩ K
    exact ⟨l, convergesTo_tail_of_converges K hl⟩
  · intro h
    have h0 := h 0
    rcases h0 with ⟨l, hl⟩
    exact ⟨l, convergesTo_of_tail_converges 0 hl⟩

/-- A sequence converges exactly when some tail is convergent. -/
lemma convergentSequence_iff_exists_tail_converges (x : RealSequence) :
    ConvergentSequence x ↔ ∃ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  constructor
  · intro hx
    rcases hx with ⟨l, hl⟩
    exact ⟨0, ⟨l, convergesTo_tail_of_converges 0 hl⟩⟩
  · rintro ⟨K, hK⟩
    rcases hK with ⟨l, hl⟩
    exact ⟨l, convergesTo_of_tail_converges K hl⟩

/-- A sequence and any convergent tail have the same limit. -/
lemma convergesTo_tail_limit_eq {x : RealSequence} {l l' : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) (hK : ConvergesTo (sequenceTail x K) l') :
    l = l' := by
  have htail := convergesTo_tail_of_converges K hx
  exact convergesTo_unique htail hK

/-- A subsequence of a real sequence is specified by a strictly increasing map of indices. -/
structure RealSubsequence (x : ℕ → ℝ) where
  /-- The index map selecting terms of the original sequence. -/
  indices : ℕ → ℕ
  /-- The selected indices are strictly increasing. -/
  strictlyIncreasing : StrictMono indices

/-- The real sequence obtained by evaluating a sequence at its selected indices. -/
def RealSubsequence.asSequence {x : ℕ → ℝ} (s : RealSubsequence x) : ℕ → ℝ :=
  fun i : ℕ => x (s.indices i)

/-- The indices of a subsequence are at least their corresponding positions. -/
lemma subsequence_indices_ge_self {x : RealSequence} (s : RealSubsequence x) :
    ∀ i, i ≤ s.indices i := by
  intro i
  exact s.strictlyIncreasing.id_le i

/-- A sequence is a subsequence of another when it is obtained from strictly increasing indices. -/
def IsRealSubsequence (x y : RealSequence) : Prop :=
  ∃ s : RealSubsequence x, y = s.asSequence

/-- A subsequence of a convergent real sequence converges to the same limit. -/
lemma convergesTo_subsequence {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (s : RealSubsequence x) :
    ConvergesTo (s.asSequence) l := by
  exact (convergesTo_iff_tendsto _ _).2
    (((convergesTo_iff_tendsto x l).1 hx).comp s.strictlyIncreasing.tendsto_atTop)

/-- Every bounded real sequence admits a convergent subsequence
(Bolzano–Weierstrass). -/
theorem Real.exists_convergent_subsequence {x : RealSequence}
    (hx : BoundedSequence x) :
    ∃ s : RealSubsequence x, ConvergentSequence (s.asSequence) := by
  have hB := (boundedSequence_iff_isBounded_range x).1 hx
  obtain ⟨L, _, φ, hφ, hL⟩ := tendsto_subseq_of_bounded hB (fun n => Set.mem_range_self n)
  exact ⟨⟨φ, hφ⟩, L, (convergesTo_iff_tendsto _ _).2 hL⟩

/-- A bounded real sequence tends to a given limit exactly when each of its
convergent subsequences tends to that limit. -/
theorem Real.tendsto_iff_convergent_subsequences_tendsto
    {x : ℕ → ℝ} {l : ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    Filter.Tendsto x Filter.atTop (nhds l) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        (∃ L : ℝ, Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L)) →
          Filter.Tendsto (x ∘ φ) Filter.atTop (nhds l) := by
  constructor
  · intro h φ hφ _
    exact h.comp hφ.tendsto_atTop
  · intro h
    by_contra hnot
    obtain ⟨s, hs, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hnot
    obtain ⟨ns, hns, hbad⟩ := Filter.exists_seq_forall_of_frequently hfreq
    obtain ⟨φ, _hφ, hnsφ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨L, _, ψ, hψ, hL⟩ := tendsto_subseq_of_bounded hx
      (x := x ∘ (ns ∘ φ)) (fun n => Set.mem_range_self _)
    have hlim := h ((ns ∘ φ) ∘ ψ) (hnsφ.comp hψ) ⟨L, hL⟩
    obtain ⟨n, hn⟩ := (hlim.eventually_mem hs).exists
    exact hbad (φ (ψ n)) hn

/-- For a nonzero real sequence with a limiting absolute successive ratio, a ratio below one forces convergence to zero and a ratio above one forces an unbounded range. -/
theorem Real.ratio_test_for_sequences (x : ℕ → ℝ) (L : ℝ)
    (hx_ne : ∀ n : ℕ, x n ≠ 0)
    (hL : Filter.Tendsto (fun n : ℕ => |x (n + 1)| / |x n|)
      Filter.atTop (nhds L)) :
    (L < 1 → Filter.Tendsto x Filter.atTop (nhds 0)) ∧
      (1 < L → ¬ Bornology.IsBounded (Set.range x)) := by
  have hx_abs_pos : ∀ n : ℕ, 0 < |x n| := fun n => abs_pos.mpr (hx_ne n)
  have hLε : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      |(|x (n + 1)| / |x n|) - L| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.1 hL
  constructor
  · intro hLt
    have hs : Summable x := summable_of_ratio_test_tendsto_lt_one hLt
      (Filter.Eventually.of_forall hx_ne) (by simpa only [Real.norm_eq_abs] using hL)
    exact hs.tendsto_atTop_zero
  · intro hgt
    -- choose `r` with `1 < r < L`
    set r : ℝ := (L + 1) / 2
    have hr_gt_one : 1 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_lt_L : r < L := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    rcases hLε (L - r) (sub_pos.mpr hr_lt_L) with ⟨M, hM⟩
    have hratio_ge : ∀ n ≥ M, |x (n + 1)| ≥ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hgt_ratio : r < |x (n + 1)| / |x n| := by
        have hlt' := (abs_lt.mp hbound).1
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hgt_mul : r * |x n| < |x (n + 1)| := by
        have hmul := (mul_lt_mul_of_pos_right hgt_ratio hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        have hcomm :
            r * |x n| = |x n| * r := by ring
        -- reorder to match the `simpa` below
        have hmul' :
            |x n| * r < |x (n + 1)| := by
          have := hmul
          simpa [hrewrite, hcomm, mul_comm, mul_left_comm, mul_assoc] using this
        simpa [hcomm, mul_comm] using hmul'
      exact le_of_lt hgt_mul
    -- geometric lower bound on the tail
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≥ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep : r * |x (M + 1 + k)| ≤ |x (M + 1 + k.succ)| := by
            have h := hratio_ge (M + 1 + k) hge
            simpa [Nat.add_assoc] using h
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul :
              r * (|x (M + 1)| * r ^ k) ≤ r * |x (M + 1 + k)| :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1)| * r ^ k.succ =
                r * (|x (M + 1)| * r ^ k) := by
                  simp [pow_succ, mul_comm, mul_left_comm]
            _ ≤ r * |x (M + 1 + k)| := hmul
            _ ≤ |x (M + 1 + k.succ)| := hstep
    intro hbounded
    obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le (s := Set.range x)).1 hbounded
    have hB : ∀ n : ℕ, |x n| ≤ B :=
      fun n => by simpa only [Real.norm_eq_abs] using hB _ (Set.mem_range_self n)
    have hpow : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr_gt_one
    obtain ⟨k, hk⟩ := ((Filter.tendsto_atTop.1 hpow)
      (B / |x (M + 1)| + 1)).exists
    have hCpos := hx_abs_pos (M + 1)
    have hupper : |x (M + 1)| * r ^ k ≤ B := (hbound_tail k).trans (hB _)
    have hlower : B < |x (M + 1)| * r ^ k := by
      have hstrict : B / |x (M + 1)| < r ^ k := by linarith
      exact (div_lt_iff₀ hCpos).1 hstrict |> fun h => by simpa [mul_comm] using h
    exact (not_lt_of_ge hupper) hlower

/-- The real sequence equal to one at even indices and zero at odd indices. -/
def alternatingZeroOneSequence : ℕ → ℝ :=
  fun n : ℕ => if n % 2 = 0 then (1 : ℝ) else 0

/-- The alternating zero-one sequence equals one at every even index. -/
lemma alternatingZeroOneSequence_even (i : ℕ) : alternatingZeroOneSequence (2 * i) = 1 := by
  simp [alternatingZeroOneSequence]

/-- The alternating zero-one sequence equals zero at every odd index. -/
lemma alternatingZeroOneSequence_odd (i : ℕ) : alternatingZeroOneSequence (2 * i + 1) = 0 := by
  simp [alternatingZeroOneSequence, Nat.add_mod]

/-- The alternating zero-one sequence has no real limit, while its even terms tend to one and its odd terms tend to zero. -/
theorem Real.alternatingZeroOne_subsequences_converge :
    (¬ ∃ l : ℝ, Filter.Tendsto alternatingZeroOneSequence Filter.atTop (nhds l)) ∧
      Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) Filter.atTop (nhds 0) := by
  have h_even_eval := alternatingZeroOneSequence_even
  have h_odd_eval := alternatingZeroOneSequence_odd
  -- the even subsequence is constantly `1`
  have h_even_const :
      (fun i : ℕ => alternatingZeroOneSequence (2 * i)) =
        fun _ : ℕ => (1 : ℝ) := by
    funext i
    exact h_even_eval i
  -- the odd subsequence is constantly `0`
  have h_odd_const :
      (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) =
        fun _ : ℕ => (0 : ℝ) := by
    funext i
    exact h_odd_eval i
  -- the even subsequence converges to `1`
  have h_even_conv :
      Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i)) Filter.atTop (nhds 1) := by
    rw [h_even_const]
    exact tendsto_const_nhds
  -- the odd subsequence converges to `0`
  have h_odd_conv :
      Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) Filter.atTop (nhds 0) := by
    rw [h_odd_const]
    exact tendsto_const_nhds
  -- the full sequence cannot converge
  have h_not_conv : ¬ ∃ l : ℝ, Filter.Tendsto alternatingZeroOneSequence Filter.atTop (nhds l) := by
    intro hconv
    rcases hconv with ⟨l, hl⟩
    have hlε : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
        |alternatingZeroOneSequence n - l| < ε := by
      simpa only [Real.dist_eq] using Metric.tendsto_atTop.1 hl
    rcases hlε (1 / 2) (by norm_num) with ⟨M, hM⟩
    have h_even := hM (2 * M) (by nlinarith)
    have h_odd := hM (2 * M + 1) (by nlinarith)
    have h1 : |1 - l| < (1 / 2 : ℝ) := by
      simpa [h_even_eval] using h_even
    have h0 : |l| < (1 / 2 : ℝ) := by
      have h0' : |0 - l| < (1 / 2 : ℝ) := by
        simpa [h_odd_eval] using h_odd
      simpa [sub_eq_add_neg] using h0'
    have htriangle : (1 : ℝ) ≤ |1 - l| + |l| := by
      have h := abs_sub_le (1 : ℝ) l 0
      -- `|1 - 0| ≤ |1 - l| + |l - 0|`
      simpa using h
    have hcontr : False := by linarith
    exact hcontr.elim
  exact ⟨h_not_conv, h_even_conv, h_odd_conv⟩


/-- If two real sequences converge to the same limit and pointwise bound a third sequence from below and above, then the third sequence converges to that limit. -/
lemma squeeze_converges {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergesTo x l := by
  intro ε hε
  rcases ha ε hε with ⟨M₁, hM₁⟩
  rcases hb ε hε with ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro n hn
  have hge₁ : n ≥ M₁ := le_trans (Nat.le_max_left _ _) hn
  have hge₂ : n ≥ M₂ := le_trans (Nat.le_max_right _ _) hn
  have hha := hM₁ n hge₁
  have hhb := hM₂ n hge₂
  have hha_bounds : -ε < a n - l ∧ a n - l < ε := abs_lt.mp hha
  have hhb_bounds : -ε < b n - l ∧ b n - l < ε := abs_lt.mp hhb
  have h_lower_x : l - ε < x n := by
    have h_lower_a : l - ε < a n := by linarith [hha_bounds.1]
    exact lt_of_lt_of_le h_lower_a (hax n)
  have h_upper_x : x n < l + ε := by
    have h_upper_b : b n < l + ε := by linarith [hhb_bounds.2]
    exact lt_of_le_of_lt (hxb n) h_upper_b
  have h_lower : -ε < x n - l := by linarith
  have h_upper : x n - l < ε := by linarith
  exact abs_lt.mpr ⟨h_lower, h_upper⟩

/-- A sequence squeezed between two convergent sequences with common limit is
itself convergent with that limit. -/
lemma squeeze_convergentSequence {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergentSequence x :=
  ⟨l, squeeze_converges (a := a) (b := b) (x := x) (l := l) hax hxb ha hb⟩

/-- Pointwise order between convergent real sequences is preserved by passage to their limits. -/
lemma limit_le_of_pointwise_le {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m)
    (hxy : ∀ n : ℕ, x n ≤ y n) :
    l ≤ m := by
  classical
  by_contra hle
  have hlt : m < l := lt_of_not_ge hle
  have hpos : 0 < l - m := sub_pos.mpr hlt
  -- work with `ε = (l - m) / 2` and use `ε / 2` in the convergence bounds
  set ε : ℝ := (l - m) / 2 with hεdef
  have hεpos : 0 < ε := by linarith
  have hε2pos : 0 < ε / 2 := by linarith
  rcases hx (ε / 2) hε2pos with ⟨M₁, hM₁⟩
  rcases hy (ε / 2) hε2pos with ⟨M₂, hM₂⟩
  let M := max M₁ M₂
  have hxM : |x M - l| < ε / 2 := hM₁ M (Nat.le_max_left _ _)
  have hyM : |y M - m| < ε / 2 := hM₂ M (Nat.le_max_right _ _)
  have hx_lower : l - ε / 2 < x M := by
    have hx_bounds := abs_lt.mp hxM
    linarith
  have hy_upper : y M < m + ε / 2 := by
    have hy_bounds := abs_lt.mp hyM
    linarith
  have hxyM : x M ≤ y M := hxy M
  have hlt' : l - m < ε := by
    have hmid : l - ε / 2 < y M := lt_of_lt_of_le hx_lower hxyM
    have hfin : l - ε / 2 < m + ε / 2 := lt_trans hmid hy_upper
    linarith
  have hge : ε ≤ l - m := by linarith [hpos, hεdef]
  have hcontra : ¬ l - m < ε := not_lt_of_ge hge
  exact hcontra hlt'

/-- A convergent sequence with pointwise nonnegative terms has a nonnegative limit. -/
lemma limit_nonneg_of_pointwise_nonneg {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) : 0 ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => (0 : ℝ))
      (y := x)
      (l := 0)
      (m := l)
      (constant_seq_converges (0 : ℝ))
      hx
      (by
        intro n
        simpa using h_nonneg n)
  simpa using h

/-- A pointwise lower bound for a convergent sequence bounds its limit below. -/
lemma limit_lower_bound_of_pointwise {x : RealSequence} {a l : ℝ}
    (hx : ConvergesTo x l) (hax : ∀ n : ℕ, a ≤ x n) : a ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => a)
      (y := x)
      (l := a)
      (m := l)
      (constant_seq_converges a)
      hx
      (by
        intro n
        simpa using hax n)
  simpa using h

/-- A pointwise upper bound for a convergent sequence bounds its limit above. -/
lemma limit_upper_bound_of_pointwise {x : RealSequence} {b l : ℝ}
    (hx : ConvergesTo x l) (hxb : ∀ n : ℕ, x n ≤ b) : l ≤ b := by
  have h :=
    limit_le_of_pointwise_le
      (x := x)
      (y := fun _ : ℕ => b)
      (l := l)
      (m := b)
      hx
      (constant_seq_converges b)
      (by
        intro n
        simpa using hxb n)
  simpa using h

/-- A convergent real sequence with nonnegative terms has a nonnegative limit, and pointwise lower and upper bounds pass to the limit. -/
lemma limit_nonneg_and_between_bounds :
    (∀ {x : RealSequence} {l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, 0 ≤ x n) → 0 ≤ l) ∧
      (∀ {x : RealSequence} {a b l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, a ≤ x n) → (∀ n : ℕ, x n ≤ b) →
          a ≤ l ∧ l ≤ b) := by
  constructor
  · intro x l hx h_nonneg
    exact limit_nonneg_of_pointwise_nonneg hx h_nonneg
  · intro x a b l hx hax hxb
    refine ⟨?_, ?_⟩
    · exact limit_lower_bound_of_pointwise hx hax
    · exact limit_upper_bound_of_pointwise hx hxb

/-- Convergence of real sequences is preserved by addition, subtraction, multiplication, and division under a nonzero limit and nonzero terms in the denominator. -/
lemma limit_add_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n + y n) (l + m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.add hy'
  exact (convergesTo_iff_tendsto (fun n : ℕ => x n + y n) (l + m)).2 h

/-- The limit of the difference of two convergent real sequences is the
difference of their limits. -/
lemma limit_sub_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n - y n) (l - m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.sub hy'
  simpa [sub_eq_add_neg] using
    (convergesTo_iff_tendsto (fun n : ℕ => x n - y n) (l - m)).2 h

/-- The limit of the termwise product of two convergent real sequences is the
product of their limits. -/
lemma limit_mul_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n * y n) (l * m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have h := hx'.mul hy'
  exact (convergesTo_iff_tendsto (fun n : ℕ => x n * y n) (l * m)).2 h

/-- If a convergent real sequence `y` has nonzero limit and no zero terms,
then the termwise quotient of convergent sequences `x` and `y` converges to
the quotient of their limits. -/
lemma limit_div_of_convergent {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) (hm : m ≠ 0)
    (hy_ne_zero : ∀ n : ℕ, y n ≠ 0) :
    ConvergesTo (fun n : ℕ => x n / y n) (l / m) := by
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have hy' := (convergesTo_iff_tendsto y m).1 hy
  have hy_ne_zero_eventually :
      ∀ᶠ n in Filter.atTop, y n ≠ 0 :=
    Filter.Eventually.of_forall hy_ne_zero
  have h_inv :
      Filter.Tendsto (fun n : ℕ => (y n)⁻¹) Filter.atTop (nhds (m⁻¹)) :=
    hy'.inv₀ hm
  have h := hx'.mul h_inv
  have h_div :
      Filter.Tendsto (fun n : ℕ => x n / y n) Filter.atTop (nhds (l / m)) :=
    by
      simpa [div_eq_mul_inv] using h
  exact (convergesTo_iff_tendsto (fun n : ℕ => x n / y n) (l / m)).2 h_div

/-- The termwise square roots of a convergent nonnegative real sequence converge to the square root of its limit. -/
lemma limit_sqrt_of_nonneg {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) :
    ConvergesTo (fun n : ℕ => Real.sqrt (x n)) (Real.sqrt l) := by
  have hx_nonneg : ∀ n : ℕ, 0 ≤ x n := h_nonneg
  -- use continuity of `Real.sqrt`
  have hx' := (convergesTo_iff_tendsto x l).1 hx
  have h := (Real.continuous_sqrt.tendsto l).comp hx'
  exact
    (convergesTo_iff_tendsto
        (fun n : ℕ => Real.sqrt (x n)) (Real.sqrt l)).2 h

/-- Taking termwise absolute values of a convergent real sequence preserves convergence and sends its limit to the absolute value of that limit. -/
lemma limit_abs_of_convergent {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) :
    ConvergesTo (fun n : ℕ => |x n|) |l| := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hineq : abs (abs (x n) - abs l) ≤ abs (x n - l) :=
    abs_abs_sub_abs_le_abs_sub (x n) l
  exact lt_of_le_of_lt hineq (hN n hn)

/-- The absolute value of a convergent real sequence is also convergent. -/
lemma abs_convergentSequence {x : RealSequence}
    (hx : ConvergentSequence x) :
    ConvergentSequence (fun n : ℕ => |x n|) := by
  rcases hx with ⟨l, hl⟩
  exact ⟨|l|, limit_abs_of_convergent hl⟩

/-- If a convergent real error sequence tends to zero and pointwise bounds the absolute error of another sequence from a fixed real value, that sequence converges to the fixed value. -/
lemma converges_of_abs_sub_le_converging_to_zero {x a : RealSequence} {x₀ : ℝ}
    (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergesTo x x₀ := by
  intro ε hε
  rcases ha ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have h_nonneg : 0 ≤ a n := by
    have h_abs_nonneg : 0 ≤ |x n - x₀| := abs_nonneg _
    exact le_trans h_abs_nonneg (hbound n)
  have hlt : a n < ε := by
    have habs := hM n hn
    have habs' : |a n| = a n := abs_of_nonneg h_nonneg
    simpa [habs'] using habs
  exact lt_of_le_of_lt (hbound n) hlt

/-- A sequence controlled by a convergent error term with vanishing limit is
convergent. -/
lemma convergentSequence_of_abs_sub_le_converging_to_zero {x a : RealSequence}
    {x₀ : ℝ} (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergentSequence x :=
  ⟨x₀, converges_of_abs_sub_le_converging_to_zero (x := x) (a := a) (x₀ := x₀)
      ha hbound⟩

/-- For a positive real base, powers converge to zero when the base is below one, while powers are unbounded when the base is above one. -/
lemma pow_sequence_converges_or_unbounded {c : ℝ} (hc_pos : 0 < c) :
    (c < 1 → ConvergesTo (fun n : ℕ => c ^ n) 0) ∧
      (1 < c → ¬ BoundedSequence (fun n : ℕ => c ^ n)) := by
  constructor
  · intro hc_lt
    have h_abs : |c| < 1 := by
      simpa [abs_of_pos hc_pos] using hc_lt
    have h_lim :
        Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one h_abs
    exact (convergesTo_iff_tendsto (fun n : ℕ => c ^ n) 0).2 h_lim
  · intro hc_gt hbounded
    rcases hbounded with ⟨B, hB⟩
    have h_tendsto :
        Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hc_gt
    have h_eventually := (Filter.tendsto_atTop.1 h_tendsto) (B + 1)
    rcases (Filter.eventually_atTop.1 h_eventually) with ⟨N, hN⟩
    have h_ge : B + 1 ≤ c ^ N := hN N (le_rfl)
    have h_abs_eq :
        |c ^ N| = c ^ N := by
      have h_nonneg : 0 ≤ c ^ N := pow_nonneg (le_of_lt hc_pos) _
      exact abs_of_nonneg h_nonneg
    have h_bound := hB N
    have h_contra : False := by
      have h_le : c ^ N ≤ B := by
        simpa [h_abs_eq] using h_bound
      linarith
    exact h_contra.elim

/-- For a real sequence with no zero terms and a convergent successive absolute ratio, a ratio limit below one implies convergence to zero, while a ratio limit above one implies that the sequence is unbounded. -/
lemma ratio_test_for_sequences {x : RealSequence} {L : ℝ}
    (hx_ne : ∀ n : ℕ, x n ≠ 0)
    (hL : ConvergesTo (fun n : ℕ => |x (n + 1)| / |x n|) L) :
    (L < 1 → ConvergesTo x 0) ∧ (1 < L → ¬ BoundedSequence x) := by
  have hx_abs_pos : ∀ n : ℕ, 0 < |x n| := fun n => abs_pos.mpr (hx_ne n)
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg
    have hpos : 0 < -L / 2 := by linarith
    rcases hL (-L / 2) hpos with ⟨N, hN⟩
    have h_nonneg : 0 ≤ |x (N + 1)| / |x N| := by
      have hden_pos : 0 < |x N| := hx_abs_pos N
      have hnum_nonneg : 0 ≤ |x (N + 1)| := abs_nonneg _
      exact div_nonneg hnum_nonneg hden_pos.le
    have hbound := hN N (le_rfl)
    have hlt : |x (N + 1)| / |x N| < L / 2 := by
      have hlt' := (abs_lt.mp hbound).2
      linarith
    have hpos' : 0 < L / 2 := lt_of_le_of_lt h_nonneg hlt
    linarith
  constructor
  · intro hLt
    -- choose `r` with `L < r < 1`
    set r : ℝ := (L + 1) / 2
    have hL_lt_r : L < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_lt_one : r < 1 := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_pos : 0 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hL_nonneg, hrdef]
    -- eventual bound on the ratio by `r`
    rcases hL (r - L) (sub_pos.mpr hL_lt_r) with ⟨M, hM⟩
    have hratio_le : ∀ n ≥ M, |x (n + 1)| ≤ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hlt : |x (n + 1)| / |x n| < r := by
        have hlt' := (abs_lt.mp hbound).2
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hlt_mul : |x (n + 1)| < r * |x n| := by
        have hmul := (mul_lt_mul_of_pos_right hlt hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        simpa [hrewrite, mul_comm, mul_left_comm, mul_assoc] using hmul
      exact le_of_lt hlt_mul
    -- compare the tail with a geometric sequence
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≤ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep := hratio_le (M + 1 + k) hge
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul_le :
              r * |x (M + 1 + k)| ≤ r * (|x (M + 1)| * r ^ k) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1 + k.succ)| = |x (M + 1 + k + 1)| := by
              simp [Nat.succ_eq_add_one, add_comm, add_left_comm]
            _ ≤ r * |x (M + 1 + k)| := by
              simpa [Nat.add_assoc] using hstep
            _ ≤ r * (|x (M + 1)| * r ^ k) := hmul_le
            _ = |x (M + 1)| * r ^ k * r := by ring_nf
            _ = |x (M + 1)| * r ^ k.succ := by
              simp [pow_succ, mul_comm, mul_left_comm]
    -- convergence of the geometric upper bound
    have hpow_conv :
        ConvergesTo (fun k : ℕ => r ^ k) 0 :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).1 hr_lt_one
    have hconst := constant_seq_converges (|x (M + 1)|)
    have hupper :
        ConvergesTo (fun k : ℕ => |x (M + 1)| * r ^ k) 0 := by
      have hmul := limit_mul_of_convergent hconst hpow_conv
      simpa [mul_zero] using hmul
    -- squeeze the absolute values of the tail
    have htail_abs :
        ConvergesTo (fun k : ℕ => |x (M + 1 + k)|) 0 := by
      refine
        squeeze_converges (a := fun _ => 0)
          (b := fun k => |x (M + 1)| * r ^ k)
          (x := fun k => |x (M + 1 + k)|) (l := 0) ?_ ?_ ?_ ?_
      · intro k
        exact abs_nonneg _
      · intro k
        exact hbound_tail k
      · simpa using (constant_seq_converges (0 : ℝ))
      · simpa using hupper
    -- translate back to the original sequence
    have htail : ConvergesTo (sequenceTail x M) 0 := by
      intro ε hε
      rcases htail_abs ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have h := hN n hn
      have h' : |x (n + (M + 1))| < ε := by
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using h
      simpa [sequenceTail, sub_eq_add_neg] using h'
    exact convergesTo_of_tail_converges M htail
  · intro hgt
    -- choose `r` with `1 < r < L`
    set r : ℝ := (L + 1) / 2
    have hr_gt_one : 1 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_lt_L : r < L := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    rcases hL (L - r) (sub_pos.mpr hr_lt_L) with ⟨M, hM⟩
    have hratio_ge : ∀ n ≥ M, |x (n + 1)| ≥ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hgt_ratio : r < |x (n + 1)| / |x n| := by
        have hlt' := (abs_lt.mp hbound).1
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hgt_mul : r * |x n| < |x (n + 1)| := by
        have hmul := (mul_lt_mul_of_pos_right hgt_ratio hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        have hcomm :
            r * |x n| = |x n| * r := by ring
        -- reorder to match the `simpa` below
        have hmul' :
            |x n| * r < |x (n + 1)| := by
          have := hmul
          simpa [hrewrite, hcomm, mul_comm, mul_left_comm, mul_assoc] using this
        simpa [hcomm, mul_comm] using hmul'
      exact le_of_lt hgt_mul
    -- geometric lower bound on the tail
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≥ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep : r * |x (M + 1 + k)| ≤ |x (M + 1 + k.succ)| := by
            have h := hratio_ge (M + 1 + k) hge
            simpa [Nat.add_assoc] using h
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul :
              r * (|x (M + 1)| * r ^ k) ≤ r * |x (M + 1 + k)| :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1)| * r ^ k.succ =
                r * (|x (M + 1)| * r ^ k) := by
                  simp [pow_succ, mul_comm, mul_left_comm]
            _ ≤ r * |x (M + 1 + k)| := hmul
            _ ≤ |x (M + 1 + k.succ)| := hstep
    -- derive a contradiction with the unbounded geometric sequence
    have hpow_unbounded :
        ¬ BoundedSequence (fun k : ℕ => r ^ k) :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).2 hr_gt_one
    intro hbounded
    rcases hbounded with ⟨B, hB⟩
    have hpow_bounded : BoundedSequence (fun k : ℕ => r ^ k) := by
      refine ⟨B / |x (M + 1)|, ?_⟩
      intro k
      have h_upper : |x (M + 1 + k)| ≤ B := hB (M + 1 + k)
      have h_lower : |x (M + 1)| * r ^ k ≤ |x (M + 1 + k)| :=
        hbound_tail k
      have hCpos : 0 < |x (M + 1)| := hx_abs_pos (M + 1)
      have hcomp : |x (M + 1)| * r ^ k ≤ B := le_trans h_lower h_upper
      have hpow_le : r ^ k ≤ B / |x (M + 1)| := by
        have hmul : |x (M + 1)| * r ^ k ≤ B := hcomp
        have hmul' :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ ≤ B * (|x (M + 1)|)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hCpos.le)
        have hne : |x (M + 1)| ≠ 0 := ne_of_gt hCpos
        have hleft :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ = r ^ k := by
          field_simp [mul_comm, mul_left_comm, mul_assoc, hne]
        have hright :
            B * (|x (M + 1)|)⁻¹ = B / |x (M + 1)| := by
          simp [div_eq_mul_inv]
        have : r ^ k ≤ B / |x (M + 1)| := by
          simpa [hleft, hright, mul_comm, mul_left_comm, mul_assoc] using hmul'
        exact this
      have hpow_nonneg : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr_pos) _
      have hpow_abs : |r ^ k| ≤ B / |x (M + 1)| := by
        have habs : |r ^ k| = r ^ k := abs_of_nonneg hpow_nonneg
        simpa [habs] using hpow_le
      simpa using hpow_abs
    exact hpow_unbounded hpow_bounded

