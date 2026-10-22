module


public import ReasLib.Analysis.Real.Sequence
public import ReasLib.Analysis.SpecificLimits.Real
public import ReasLib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.Cases

@[expose] public section

open scoped BigOperators
open Metric

section Chap02
section Section01

/- Definition 2.1.1: A sequence of real numbers is a function `x : ℕ → ℝ`,
whose `n`-th term is denoted `x n` (often written `xₙ`), and also denoted
`{x_n}_{n=1}^{\infty}`. The sequence is bounded if there exists `B : ℝ` with
`|x n| ≤ B` for all `n`. It is bounded below if there is `B` with `B ≤ x n`
for all `n`, and bounded above if there is `B` with `x n ≤ B` for all `n`. -/
#check (RealSequence : Type)

/- Definition 2.1.1: A real sequence is bounded when its terms have a uniform absolute bound. -/
#check (BoundedSequence : RealSequence → Prop)

/- Definition 2.1.1: A real sequence is bounded below when its terms have a uniform lower bound. -/
#check (BoundedBelowSequence : RealSequence → Prop)

/- Definition 2.1.1: A real sequence is bounded above when its terms have a uniform upper bound. -/
#check (BoundedAboveSequence : RealSequence → Prop)

/- Definition 2.1.1: Boundedness of a sequence agrees with boundedness of its range in `ℝ`. -/
#check (boundedSequence_iff_isBounded_range :
  ∀ x : RealSequence, BoundedSequence x ↔ Bornology.IsBounded (Set.range x))

/- Definition 2.1.1: A sequence is bounded above exactly when its range is bounded above as a subset of `ℝ`. -/
#check (boundedAboveSequence_iff_bddAbove_range :
  ∀ x : RealSequence, BoundedAboveSequence x ↔ BddAbove (Set.range x))

/- Definition 2.1.1: A sequence is bounded below exactly when its range is bounded below as a subset of `ℝ`. -/
#check (boundedBelowSequence_iff_bddBelow_range :
  ∀ x : RealSequence, BoundedBelowSequence x ↔ BddBelow (Set.range x))

/- Definition 2.1.2: A real sequence `x` converges to `l` if for every
`ε > 0` there is an `M : ℕ` such that `|x n - l| < ε` whenever `n ≥ M`.
Such an `l` is called a limit of the sequence, and a sequence with some
limit is called convergent (otherwise divergent). -/
#check (ConvergesTo : RealSequence → ℝ → Prop)

/- A real sequence is convergent if it admits a (necessarily unique) limit. -/
#check (ConvergentSequence : RealSequence → Prop)

/- Definition 2.1.2: The epsilon-bound definition agrees with `Filter.Tendsto` at `atTop`. -/
#check (convergesTo_iff_tendsto :
  ∀ (x : RealSequence) (l : ℝ),
    ConvergesTo x l ↔ Filter.Tendsto x Filter.atTop (nhds l))

/- A constant real sequence converges to its constant value. -/
#check (constant_seq_converges :
  ∀ a : ℝ, ConvergesTo (fun _ : ℕ => a) a)

/- Example 2.1.3: The constant sequence `1, 1, 1, …` converges to `1`; for any
`ε > 0` one may take `M = 1`, giving `|x n - x| = |1 - 1| < ε` for every `n`. -/
#check (tendsto_const_nhds :
  Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))

/- Example 2.1.4: The sequence `x n = 1 / n` (starting at `n = 1`) is
convergent with limit `0`; the proof picks `M` with `1 / M < ε` by the
Archimedean property and then estimates `|x n - 0| ≤ 1 / M` for all `n ≥ M`. -/
#check (tendsto_one_div_add_atTop_nhds_zero_nat :
  Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0))

/- Example 2.1.4: The reciprocal successor sequence converges to zero in the source convergence predicate. -/
#check (inv_nat_converges_to_zero :
  ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0)

/- Example 2.1.5: The alternating sign sequence `{(-1)^n}` is divergent. If it
had a limit `x`, then taking `ε = 1/2` and comparing an even term and the next
odd term would force both `|1 - x| < 1/2` and `|-1 - x| < 1/2`, which is
impossible. -/
#check (Real.not_exists_tendsto_neg_one_pow :
  ¬ ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) Filter.atTop (nhds l))

/- Proposition 2.1.6: A convergent sequence has a unique limit. If a real
sequence converges to both `l` and `l'`, then `l = l'`. -/
#check (convergesTo_unique :
  ∀ {x : RealSequence} {l l' : ℝ},
    ConvergesTo x l → ConvergesTo x l' → l = l')

/- Proposition 2.1.7: Every convergent real sequence is bounded. -/
#check (convergentSequence_bounded :
  ∀ {x : RealSequence}, ConvergentSequence x → BoundedSequence x)

/- Example 2.1.8: The sequence `((n^2 + 1) / (n^2 + n))` (starting at `n = 1`)
converges to `1`; choosing `M` with `1 / M < ε` yields
`| (n^2 + 1) / (n^2 + n) - 1 | < ε` for all `n ≥ M`. -/
#check (Real.tendsto_quadratic_fraction :
  Filter.Tendsto
    (fun n : ℕ =>
      ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)))
    Filter.atTop (nhds 1))

/- Example 2.1.8: The absolute difference between the shifted quadratic fraction and one is its exact error. -/
#check (Real.quadratic_fraction_abs_sub_eq :
  ∀ n : ℕ,
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| =
      (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)))

/- Example 2.1.8: The absolute error of the shifted quadratic fraction is bounded by the reciprocal successor. -/
#check (Real.quadratic_fraction_abs_le_inv :
  ∀ n : ℕ,
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| ≤
      (1 : ℝ) / (n + 1))

/- Definition 2.1.9: A sequence `{x_n}` is monotone increasing if
`x n ≤ x (n + 1)` for every `n`, monotone decreasing if `x n ≥ x (n + 1)` for
every `n`, and monotone if it is either monotone increasing or monotone
decreasing. -/
#check (MonotoneIncreasingSequence : RealSequence → Prop)

/- A real sequence with nonincreasing successive terms. -/
/- Definition 2.1.9: A sequence is decreasing when each term is at least its successor. -/
#check (MonotoneDecreasingSequence : RealSequence → Prop)

/- A real sequence that is either increasing or decreasing. -/
/- Definition 2.1.9: A monotone sequence is increasing or decreasing. -/
#check (MonotoneSequence : RealSequence → Prop)

/- Definition 2.1.9: Successor-step increase is equivalent to monotonicity on `ℕ`. -/
#check (monotoneIncreasingSequence_iff_monotone :
  ∀ x : RealSequence, MonotoneIncreasingSequence x ↔ Monotone x)

/- Definition 2.1.9: Successor-step decrease is equivalent to antitonicity on `ℕ`. -/
#check (monotoneDecreasingSequence_iff_antitone :
  ∀ x : RealSequence, MonotoneDecreasingSequence x ↔ Antitone x)

/- A bounded monotone increasing real sequence converges to the supremum of
its range. -/
#check (monotoneIncreasingSequence_tendsto_sup :
  ∀ {x : RealSequence}, MonotoneIncreasingSequence x → BoundedSequence x →
    ConvergesTo x (sSup (Set.range x)))

/- A bounded monotone decreasing real sequence converges to the infimum of
its range. -/
#check (monotoneDecreasingSequence_tendsto_inf :
  ∀ {x : RealSequence}, MonotoneDecreasingSequence x → BoundedSequence x →
    ConvergesTo x (sInf (Set.range x)))

/- Theorem 2.1.10 (monotone convergence theorem): A monotone sequence
`{x_n}` is bounded if and only if it is convergent. If `{x_n}` is monotone
increasing and bounded, then its limit equals `sup {x_n : n ∈ ℕ}`; if
monotone decreasing and bounded, then its limit equals `inf {x_n : n ∈ ℕ}`. -/
#check (@monotone_sequence_bounded_iff_convergent :
  ∀ {x : RealSequence}, MonotoneSequence x →
    (BoundedSequence x ↔ ConvergentSequence x))

/- Example 2.1.11: The sequence `x n = 1 / √(n + 1)` is bounded below by `0`,
monotone decreasing since `√(n + 2) ≥ √(n + 1)`, and hence bounded. By the
monotone convergence theorem its limit equals its infimum, which is `0`, so
`lim_{n → ∞} 1 / √(n + 1) = 0`. -/
#check (Real.inv_sqrt_nat_succ_properties :
  Antitone (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
    BddBelow (Set.range (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1))) ∧
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1))
        Filter.atTop (nhds 0))

/- Example 2.1.12: The harmonic partial sums `1 + 1/2 + … + 1/n` form a
monotone increasing sequence. Although the growth is slow, the sequence is not
bounded above and therefore does not converge; this unboundedness will be
proved later using series. -/
#check (Real.harmonic_partial_sums_unbounded :
  Monotone
    (fun n : ℕ =>
      Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) ∧
    ¬ BddAbove (Set.range
      (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1)))))

/- Proposition 2.1.13: For a nonempty bounded subset `S ⊆ ℝ` there are
monotone sequences `{x_n}` and `{y_n}` with terms in `S` such that
`lim_{n → ∞} x_n = sup S` and `lim_{n → ∞} y_n = inf S`. -/
#check (Real.exists_monotone_sequences_tendsto_sSup_sInf :
  ∀ {S : Set ℝ}, S.Nonempty → Bornology.IsBounded S →
    ∃ x y : ℕ → ℝ,
      (∀ n : ℕ, x n ∈ S) ∧ (∀ n : ℕ, y n ∈ S) ∧
        Monotone x ∧ Antitone y ∧
          Filter.Tendsto x Filter.atTop (nhds (sSup S)) ∧
            Filter.Tendsto y Filter.atTop (nhds (sInf S)))

/- Definition 2.1.14: For a real sequence `x` and `K ∈ ℕ`, the `K`-tail
(`tail`) is the sequence starting at the `(K+1)`-st term, written
`{x_{n+K}}_{n=1}^{∞}` or `{x_n}_{n=K+1}^{∞}`. -/
#check (sequenceTail : RealSequence → ℕ → RealSequence)

/- A convergent sequence remains convergent after removing finitely many
initial terms; the limit is unchanged. -/
#check (convergesTo_tail_of_converges :
  ∀ {x : RealSequence} {l : ℝ} (K : ℕ), ConvergesTo x l →
    ConvergesTo (sequenceTail x K) l)

/- If a tail of a sequence converges, then so does the whole sequence, with
the same limit. -/
#check (convergesTo_of_tail_converges :
  ∀ {x : RealSequence} {l : ℝ} (K : ℕ),
    ConvergesTo (sequenceTail x K) l → ConvergesTo x l)

/- Proposition 2.1.15: For a real sequence `{x_n}`, the following are
equivalent: (i) the sequence converges; (ii) every `K`-tail
`{x_{n+K}}_{n=1}^{∞}` converges for all `K ∈ ℕ`; (iii) some `K`-tail converges.
Moreover, whenever these limits exist, they agree for all `K`, so
`lim_{n → ∞} x_n = lim_{n → ∞} x_{n+K}`. -/
#check (convergentSequence_iff_all_tails_converge :
  ∀ x : RealSequence,
    ConvergentSequence x ↔ ∀ K : ℕ, ConvergentSequence (sequenceTail x K))

/- If some tail of a real sequence converges, then the entire sequence
converges, and conversely a convergent sequence has a convergent tail. -/
#check (convergentSequence_iff_exists_tail_converges :
  ∀ x : RealSequence,
    ConvergentSequence x ↔ ∃ K : ℕ, ConvergentSequence (sequenceTail x K))

/- Any limit of a sequence agrees with the limit of each of its tails. -/
#check (convergesTo_tail_limit_eq :
  ∀ {x : RealSequence} {l l' : ℝ} (K : ℕ),
    ConvergesTo x l → ConvergesTo (sequenceTail x K) l' → l = l')

/- Definition 2.1.16: Given a real sequence `{x_n}` and a strictly increasing
sequence of indices `n₁ < n₂ < n₃ < …`, the extracted sequence `i ↦ x (n i)` is
called a subsequence of `{x_n}`. -/
#check (RealSubsequence : (ℕ → ℝ) → Type)

/- Definition 2.1.16: The extracted sequence evaluates the original sequence at its selected indices. -/
#check (RealSubsequence.asSequence :
  ∀ {x : RealSequence}, RealSubsequence x → RealSequence)

/- The indices of a subsequence eventually dominate their position: `i ≤ n_i` for all `i`. -/
#check (subsequence_indices_ge_self :
  ∀ {x : RealSequence}, (s : RealSubsequence x) →
    ∀ i : ℕ, i ≤ s.indices i)

/- Definition 2.1.16: A sequence is a subsequence when it is obtained from strictly increasing indices. -/
#check (IsRealSubsequence : RealSequence → RealSequence → Prop)

/- Proposition 2.1.17: If a real sequence `{x_n}` converges, then every
strictly increasing subsequence `{x_{n_i}}` also converges, with the same
limit as the original sequence: `lim_{n → ∞} x_n = lim_{i → ∞} x_{n_i}`. -/
#check (convergesTo_subsequence :
  ∀ {x : RealSequence} {l : ℝ}, ConvergesTo x l →
    (s : RealSubsequence x) → ConvergesTo (s.asSequence) l)

/- The parity-defined real sequence used in the following example. -/
#check (alternatingZeroOneSequence : ℕ → ℝ)

/- Example 2.1.18: A sequence can have convergent subsequences without being
convergent itself. The alternating sequence `0, 1, 0, 1, …` is defined by
`x n = 0` for odd `n` and `x n = 1` for even `n`; its even-indexed subsequence
converges to `1`, its odd-indexed subsequence converges to `0`, but the
full sequence is divergent. Compare Proposition 2.1.15. -/
#check (Real.alternatingZeroOne_subsequences_converge :
  (¬ ∃ l : ℝ, Filter.Tendsto alternatingZeroOneSequence Filter.atTop (nhds l)) ∧
    Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1))
      Filter.atTop (nhds 0))

end Section01
end Chap02
