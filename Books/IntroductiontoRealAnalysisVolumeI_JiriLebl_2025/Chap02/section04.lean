module

public import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section01
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Parity

@[expose] public section Chap02
section Section04

/-- Definition 2.4.1: A real sequence `{xₙ}` is called a *Cauchy sequence* if
for every `ε > 0` there exists `M ∈ ℕ` such that for all `n, k ≥ M` we have
`|x n - x k| < ε`. -/
def CauchySequence (x : RealSequence) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → |x n - x k| < ε

/-- The book's notion of a Cauchy sequence of real numbers coincides with the
standard `CauchySeq` predicate from mathlib. -/
lemma cauchySequence_iff_cauchySeq (x : RealSequence) :
    CauchySequence x ↔ CauchySeq x := by
  constructor
  · intro hx
    refine (Metric.cauchySeq_iff (u := x)).2 ?_
    intro ε hε
    rcases hx ε hε with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n hn k hk
    simpa [Real.dist_eq] using hM hn hk
  · intro hx
    have hx' := (Metric.cauchySeq_iff (u := x)).1 hx
    intro ε hε
    rcases hx' ε hε with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n k hn hk
    simpa [Real.dist_eq] using hM n hn k hk

/-- Example 2.4.2: The sequence `1 / n` (with indexing starting at `n = 1`) is
Cauchy. -/
lemma example_242_one_div_nat_cauchy :
    CauchySequence (fun n : ℕ => (1 : ℝ) / (n.succ)) := by
  refine (cauchySequence_iff_cauchySeq _).2 ?_
  simpa only [Nat.cast_succ] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq

/- Explicit values of consecutive even and odd powers of `-1`: for every
`m : ℕ`, `(-1 : ℝ) ^ (2 * m) = 1 ∧ (-1 : ℝ) ^ (2 * m + 1) = -1`.
The two canonical identities below give both conjuncts, since `2 * m` is
even and `2 * m + 1` is odd. -/
#check (Even.neg_one_pow : ∀ {n : ℕ}, Even n → (-1 : ℝ) ^ n = 1)
#check (Odd.neg_one_pow : ∀ {n : ℕ}, Odd n → (-1 : ℝ) ^ n = -1)

/- The absolute difference of consecutive powers of `-1` is `2`.
Specializing the exponent to `n = 2 * m` gives
`|(-1 : ℝ) ^ (2 * m) - (-1 : ℝ) ^ (2 * m + 1)| = 2` for every `m : ℕ`. -/
#check (abs_neg_one_pow_sub_pow_succ :
  ∀ n : ℕ, |(-1 : ℝ) ^ n - (-1 : ℝ) ^ (n + 1)| = 2)

/-- Example 2.4.3: The sequence `{ (-1)^n }_{n = 1}^∞` is not Cauchy. -/
lemma example_243_neg_one_pow_not_cauchy :
    ¬ CauchySequence (fun n : ℕ => (-1 : ℝ) ^ n.succ) := by
  intro h
  apply Real.not_cauchySeq_neg_one_pow
  exact (cauchySeq_shift (u := fun n : ℕ => (-1 : ℝ) ^ n) 1).1
    ((cauchySequence_iff_cauchySeq _).1 h)

/- Proposition 2.4.4: Every Cauchy real sequence is bounded.
The identifications `cauchySequence_iff_cauchySeq` and
`boundedSequence_iff_isBounded_range` translate the hypothesis and conclusion
of the canonical statement below into `CauchySequence x → BoundedSequence x`. -/
#check (CauchySeq.isBounded_range :
  ∀ {x : ℕ → ℝ}, CauchySeq x → Bornology.IsBounded (Set.range x))

/- A convergent real sequence is Cauchy.
By the definition of `ConvergentSequence` and `convergesTo_iff_tendsto`,
convergence means that there exists `l : ℝ` with
`Filter.Tendsto x Filter.atTop (nhds l)`. Applying the canonical statement
to that limit and using `cauchySequence_iff_cauchySeq` gives
`ConvergentSequence x → CauchySequence x`. -/
#check (Filter.Tendsto.cauchySeq :
  ∀ {x : ℕ → ℝ} {l : ℝ}, Filter.Tendsto x Filter.atTop (nhds l) → CauchySeq x)

/- A Cauchy real sequence converges by completeness of `ℝ`.
The identification `cauchySequence_iff_cauchySeq` translates the hypothesis;
the definition of `ConvergentSequence` and `convergesTo_iff_tendsto` identify
the existence of the real limit below with the book's convergence predicate.
Thus this gives `CauchySequence x → ConvergentSequence x`. -/
#check (cauchySeq_tendsto_of_complete :
  ∀ {x : ℕ → ℝ}, CauchySeq x → ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l))

/- Theorem 2.4.5: A sequence of real numbers is Cauchy if and only if it
converges (using completeness of `ℝ`).
By definition, `CauchySeq x` is `Cauchy (Filter.map x Filter.atTop)`.
Using `cauchySequence_iff_cauchySeq`, the definition of `ConvergentSequence`,
and `convergesTo_iff_tendsto`, the canonical equivalence below is exactly
`CauchySequence x ↔ ConvergentSequence x` for every real sequence `x`,
with an unrestricted real limit. -/
#check (cauchy_map_iff_exists_tendsto :
  ∀ {x : ℕ → ℝ}, CauchySeq x ↔ ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l))
end Section04
end Chap02
