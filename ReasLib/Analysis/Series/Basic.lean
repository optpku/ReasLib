/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# One-based infinite series

`partialSumsFromOne` sums a sequence from index one. The convergence
predicates use Mathlib's `HasSum` and `Summable` on the shifted sequence.
The Cauchy condition on consecutive partial sums is equivalent to
uniform smallness of finite tail sums far enough along the series.

For nonnegative real terms, boundedness of the partial sums
characterizes convergence. Termwise comparison transfers convergence
to smaller nonnegative series, and absolute convergence implies
convergence in a complete normed additive group.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.5.
-/

namespace ReasLib

open BigOperators
open scoped BigOperators Topology

variable {α : Type*}
variable [NormedAddCommGroup α]

/-- For a sequence `x : ℕ → α`, the one-based partial sum through `k` is
`∑_{n=1}^k x n`, represented as a finite sum over `Finset.Icc 1 k`. -/
public def partialSumsFromOne [AddCommMonoid α] (x : ℕ → α) (k : ℕ) : α :=
  (Finset.Icc 1 k).sum fun n => x n

/-- The one-based partial sum equals a range sum after shifting the index. -/
public lemma partialSumsFromOne_eq_sum_range_succ {β : Type*} [AddCommMonoid β]
    (x : ℕ → β) (k : ℕ) :
    partialSumsFromOne x k =
      (Finset.range k).sum (fun n => x (n + 1)) := by
  classical
  induction k with
  | zero =>
      simp [partialSumsFromOne]
  | succ k ih =>
      have hIcc :
          partialSumsFromOne x (Nat.succ k) =
            partialSumsFromOne x k + x (k + 1) := by
        have hle : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        simpa [partialSumsFromOne, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Finset.sum_Icc_succ_top (a := 1) (b := k) (f := x) hle)
      calc
        partialSumsFromOne x (Nat.succ k)
            = partialSumsFromOne x k + x (k + 1) := hIcc
        _ = (Finset.range k).sum (fun n => x (n + 1)) + x (k + 1) := by simp [ih]
        _ = (Finset.range (Nat.succ k)).sum (fun n => x (n + 1)) := by
              simp [Finset.sum_range_succ]

variable [NormedAddCommGroup α]

/-- Convergence of the series `∑_{n=1}^{∞} x n` to a limit `ℓ`, expressed via
the convergence of the partial sums `∑_{n=1}^k x n` as `k → ∞`. -/
public abbrev SeriesConvergesTo (x : ℕ → α) (ℓ : α) : Prop :=
  HasSum (fun n => x (n + 1)) ℓ

/-- The series `∑_{n=1}^{∞} x n` is convergent if its partial sums have some
limit. -/
public abbrev SeriesConvergent (x : ℕ → α) : Prop :=
  Summable (fun n => x (n + 1))

/-- A divergent series is one whose partial sums do not converge. -/
public abbrev SeriesDivergent (x : ℕ → α) : Prop :=
  ¬ SeriesConvergent x

/-- A one-based series is Cauchy when its sequence of partial sums forms a
Cauchy sequence. -/
public abbrev SeriesCauchy (x : ℕ → α) : Prop :=
  CauchySeq fun k : ℕ => partialSumsFromOne x k

/-- The one-based convergence predicate unfolds to the shifted `HasSum` statement. -/
public lemma seriesConvergesTo_iff_hasSum_shift (x : ℕ → α) (ℓ : α) :
    SeriesConvergesTo x ℓ ↔ HasSum (fun n => x (n + 1)) ℓ := by
  rfl

/-- The one-based convergence predicate is definitionally `Summable` for the
sequence shifted to start at index `1`. -/
public lemma seriesConvergent_iff_summable (x : ℕ → α) :
    SeriesConvergent x ↔ Summable (fun n => x (n + 1)) := by
  rfl

/-- When the series `∑_{n=1}^{∞} x n` converges to `ℓ`, the limit equals the
`tsum` of the underlying sequence indexed from `1`. -/
public lemma series_limit_eq_tsum {x : ℕ → α} {ℓ : α} :
    SeriesConvergesTo x ℓ ↔
      Summable (fun n => x (n + 1)) ∧ tsum (fun n => x (n + 1)) = ℓ := by
  constructor
  · intro h
    exact ⟨h.summable, h.tsum_eq⟩
  · rintro ⟨hs, htsum⟩
    change HasSum (fun n => x (n + 1)) ℓ
    simpa [htsum] using (hs.hasSum)

/-- Convergence of a one-based series is unchanged by discarding any finite
initial segment. -/
public lemma series_convergent_iff_convergent_tail (x : ℕ → α) (M : ℕ) :
    SeriesConvergent x ↔ SeriesConvergent (fun n => x (n + (M - 1))) := by
  cases M with
  | zero =>
      simp [SeriesConvergent]
  | succ M =>
      -- now `M - 1 = M`
      simpa [SeriesConvergent, Nat.succ_sub_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using
        (summable_nat_add_iff (k := M) (f := fun n => x (n + 1))).symm

/-- Split partial sums into an initial segment plus a tail over `Icc (n+1) k`. -/
public lemma partialSumsFromOne_add_tail {β : Type*} [AddCommMonoid β]
    (x : ℕ → β) {n k : ℕ} (hnk : n ≤ k) :
    partialSumsFromOne x k =
      partialSumsFromOne x n + (Finset.Icc (n + 1) k).sum (fun i => x i) := by
  classical
  induction k generalizing n with
  | zero =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
      subst hn0
      simp [partialSumsFromOne]
  | succ k ih =>
      have hsum :
          partialSumsFromOne x (Nat.succ k) =
            partialSumsFromOne x k + x (k + 1) := by
        have hle : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        simpa [partialSumsFromOne, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Finset.sum_Icc_succ_top (a := 1) (b := k) (f := x) hle)
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · have hnk' : n ≤ k := Nat.lt_succ_iff.mp hlt
        have htail :
            (Finset.Icc (n + 1) (Nat.succ k)).sum (fun i => x i) =
              (Finset.Icc (n + 1) k).sum (fun i => x i) + x (k + 1) := by
          have hle : n + 1 ≤ k + 1 := Nat.succ_le_succ hnk'
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            (Finset.sum_Icc_succ_top (a := n + 1) (b := k) (f := x) hle)
        calc
          partialSumsFromOne x (Nat.succ k)
              = partialSumsFromOne x k + x (k + 1) := hsum
          _ = (partialSumsFromOne x n + (Finset.Icc (n + 1) k).sum (fun i => x i)) + x (k + 1) := by
                simp [ih hnk', add_left_comm, add_comm]
          _ = partialSumsFromOne x n + ((Finset.Icc (n + 1) k).sum (fun i => x i) + x (k + 1)) := by
                simp [add_assoc]
          _ = partialSumsFromOne x n + (Finset.Icc (n + 1) (Nat.succ k)).sum (fun i => x i) := by
                simpa using congrArg (fun t => partialSumsFromOne x n + t) htail.symm
      · have hlt : (Nat.succ k) < Nat.succ k + 1 := Nat.lt_succ_self (Nat.succ k)
        simp [Finset.Icc_eq_empty_of_lt, hlt]

/-- The difference of partial sums is the tail sum over `Icc (n+1) k`. -/
public lemma partialSumsFromOne_sub_eq_tail {β : Type*} [AddCommGroup β]
    (x : ℕ → β) {n k : ℕ} (hnk : n ≤ k) :
    partialSumsFromOne x k - partialSumsFromOne x n =
      (Finset.Icc (n + 1) k).sum (fun i => x i) := by
  have h := partialSumsFromOne_add_tail (x := x) (n := n) (k := k) hnk
  have h' := congrArg (fun t => t - partialSumsFromOne x n) h
  simpa [add_sub_cancel_left] using h'

/-- Distance between partial sums equals the norm of the corresponding tail sum. -/
public lemma dist_partialSums_eq_norm_tail (x : ℕ → α) {n k : ℕ} (hnk : n ≤ k) :
    dist (partialSumsFromOne x n) (partialSumsFromOne x k) =
      ‖(Finset.Icc (n + 1) k).sum (fun i => x i)‖ := by
  have h := partialSumsFromOne_sub_eq_tail (x := x) (n := n) (k := k) hnk
  calc
    dist (partialSumsFromOne x n) (partialSumsFromOne x k)
        = dist (partialSumsFromOne x k) (partialSumsFromOne x n) := by
            simp [dist_comm]
    _ = ‖partialSumsFromOne x k - partialSumsFromOne x n‖ := by
          simp [dist_eq_norm]
    _ = ‖(Finset.Icc (n + 1) k).sum (fun i => x i)‖ := by
          simp [h]

/-- A one-based series is Cauchy exactly when its finite tail sums are
arbitrarily small uniformly beyond some index. -/
public lemma series_cauchy_iff_tail_norm_small (x : ℕ → α) :
    SeriesCauchy x ↔
      ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → n < k →
        ‖(Finset.Icc (n + 1) k).sum (fun i => x i)‖ < ε := by
  constructor
  · intro h ε hε
    have hC :
        ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
          dist (partialSumsFromOne x m) (partialSumsFromOne x n) < ε :=
      (Metric.cauchySeq_iff).1 (by simpa [SeriesCauchy] using h)
    obtain ⟨M, hM⟩ := hC ε hε
    refine ⟨M, ?_⟩
    intro n k hn hk
    have hk' : M ≤ k := le_trans hn (Nat.le_of_lt hk)
    have hdist : dist (partialSumsFromOne x n) (partialSumsFromOne x k) < ε := hM n hn k hk'
    have hnk : n ≤ k := Nat.le_of_lt hk
    simpa [dist_partialSums_eq_norm_tail (x := x) (n := n) (k := k) hnk] using hdist
  · intro h
    refine (Metric.cauchySeq_iff).2 ?_
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, ?_⟩
    intro m hm n hn
    cases le_total m n with
    | inl hmn =>
        cases lt_or_eq_of_le hmn with
        | inl hlt =>
            have htail :
                ‖(Finset.Icc (m + 1) n).sum (fun i => x i)‖ < ε := hM hm hlt
            have hdist :
                dist (partialSumsFromOne x m) (partialSumsFromOne x n) =
                  ‖(Finset.Icc (m + 1) n).sum (fun i => x i)‖ :=
              dist_partialSums_eq_norm_tail (x := x) (n := m) (k := n) (Nat.le_of_lt hlt)
            simpa [hdist] using htail
        | inr hEq =>
            subst hEq
            simpa [dist_self] using hε
    | inr hnm =>
        cases lt_or_eq_of_le hnm with
        | inl hlt =>
            have htail :
                ‖(Finset.Icc (n + 1) m).sum (fun i => x i)‖ < ε := hM hn hlt
            have hdist :
                dist (partialSumsFromOne x n) (partialSumsFromOne x m) =
                  ‖(Finset.Icc (n + 1) m).sum (fun i => x i)‖ :=
              dist_partialSums_eq_norm_tail (x := x) (n := n) (k := m) (Nat.le_of_lt hlt)
            have hdist' :
                dist (partialSumsFromOne x m) (partialSumsFromOne x n) =
                  ‖(Finset.Icc (n + 1) m).sum (fun i => x i)‖ := by
              simpa [dist_comm] using hdist
            simpa [hdist'] using htail
        | inr hEq =>
            subst hEq
            simpa [dist_self] using hε

/-- If a one-based series converges, its sequence of terms tends to zero. -/
public lemma series_convergent_tendsto_zero {x : ℕ → α} (hx : SeriesConvergent x) :
    Filter.Tendsto (fun n => x n) Filter.atTop (𝓝 (0 : α)) := by
  have hsum_tail : Summable (fun n => x (n + 1)) := by
    simpa [SeriesConvergent] using hx
  have hsum : Summable x :=
    (summable_nat_add_iff (k := 1) (f := x)).1 hsum_tail
  exact hsum.tendsto_atTop_zero

/-- One-based series limits are preserved by scalar multiplication. -/
public lemma series_convergesTo_smul {x : ℕ → ℝ} {α s : ℝ}
    (hx : SeriesConvergesTo x s) :
    SeriesConvergesTo (fun n => α * x n) (α * s) := by
  simpa [SeriesConvergesTo] using hx.mul_left α

/-- One-based series limits are preserved by termwise addition. -/
public lemma series_convergesTo_add {x y : ℕ → ℝ} {sx sy : ℝ}
    (hx : SeriesConvergesTo x sx) (hy : SeriesConvergesTo y sy) :
    SeriesConvergesTo (fun n => x n + y n) (sx + sy) := by
  simpa [SeriesConvergesTo] using hx.add hy

/-- For a nonnegative real sequence, one-based convergence is equivalent to
boundedness above of the partial sums. -/
public lemma series_convergent_nonneg_iff_bddAbove {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    SeriesConvergent x ↔
      BddAbove (Set.range fun k : ℕ => partialSumsFromOne x k) := by
  constructor
  · intro hsum
    have hsum' : Summable (fun n => x (n + 1)) := by
      simpa [SeriesConvergent] using hsum
    refine ⟨tsum (fun n => x (n + 1)), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hx' : ∀ n, 0 ≤ x (n + 1) := by
      intro n
      exact hx (n + 1)
    simpa [partialSumsFromOne_eq_sum_range_succ] using
      (hsum'.sum_le_tsum (Finset.range k) (fun n _ => hx' n))
  · intro hbdd
    obtain ⟨c, hc⟩ := hbdd
    have hx' : ∀ n, 0 ≤ x (n + 1) := by
      intro n
      exact hx (n + 1)
    have hle : ∀ n, (Finset.range n).sum (fun i => x (i + 1)) ≤ c := by
      intro n
      have h' : partialSumsFromOne x n ≤ c := hc ⟨n, rfl⟩
      simpa [partialSumsFromOne_eq_sum_range_succ] using h'
    have hsum : Summable (fun n => x (n + 1)) :=
      summable_of_sum_range_le hx' hle
    simpa [SeriesConvergent] using hsum

/-- A one-based series is absolutely convergent when its series of norms
converges. It is conditionally convergent when it converges without being
absolutely convergent. -/
public abbrev SeriesAbsolutelyConvergent (x : ℕ → α) : Prop :=
  SeriesConvergent (fun n => (‖x n‖ : ℝ))

/-- Predicate for convergence without absolute convergence. -/
public abbrev SeriesConditionallyConvergent (x : ℕ → α) : Prop :=
  SeriesConvergent x ∧ ¬ SeriesAbsolutelyConvergent x

/-- In a complete normed additive group, absolute convergence implies convergence. -/
public lemma series_convergent_of_abs_convergent [CompleteSpace α] {x : ℕ → α}
    (h : SeriesAbsolutelyConvergent x) :
    SeriesConvergent x := by
  have hsum_norm : Summable (fun n => ‖x (n + 1)‖) := by
    simpa [SeriesAbsolutelyConvergent, SeriesConvergent] using h
  have hsum : Summable (fun n => x (n + 1)) :=
    hsum_norm.of_norm
  simpa [SeriesConvergent] using hsum

/-- For nonnegative real terms bounded by a convergent series, the smaller
series converges; equivalently, divergence of the smaller series forces
divergence of the larger one. -/
public lemma series_convergent_of_le {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 ≤ x n ∧ x n ≤ y n) (hy : SeriesConvergent y) :
    SeriesConvergent x := by
  have hy' : Summable (fun n => y (n + 1)) :=
    (seriesConvergent_iff_summable (x := y)).1 hy
  have hx_nonneg : ∀ n, 0 ≤ x (n + 1) := fun n => (hxy (n + 1)).1
  have hxy' : ∀ n, x (n + 1) ≤ y (n + 1) := fun n => (hxy (n + 1)).2
  have hx' : Summable (fun n => x (n + 1)) :=
    Summable.of_nonneg_of_le hx_nonneg hxy' hy'
  exact (seriesConvergent_iff_summable (x := x)).2 hx'

/-- Divergence transfers from a nonnegative series to any pointwise larger series. -/
public lemma series_divergent_of_le {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 ≤ x n ∧ x n ≤ y n) (hx : SeriesDivergent x) :
    SeriesDivergent y := by
  intro hy
  apply hx
  exact series_convergent_of_le hxy hy

end ReasLib
