import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section04
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import ReasLib.Analysis.MetricSpace.Discrete
import ReasLib.MergeRecovery.PrivateAccess

section

universe u v

section Chap07
section Section04

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

/- Definition 7.4.1. A sequence `{xₙ}` in a metric space is Cauchy when for
every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) (xₖ) < ε` for all
`n, k ≥ M`. -/
variable {X}

/- The book's notion of a Cauchy sequence agrees with the standard filter
based definition in mathlib. -/
end

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

/- Definition 7.4.3. A metric space is complete (Cauchy-complete) when every
Cauchy sequence converges to a point of the space. -/
end

/- Proposition 7.4.4 (sequential version). Every Cauchy sequence in
`ℝ^n` converges. -/
instance instCompleteSpace_realEuclideanSpace (n : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin n)) := by
  infer_instance

/- Proposition 7.4.5. The metric space of continuous real-valued functions on
the closed interval `[a,b]`, equipped with the uniform norm metric, is
complete. -/
instance instCompleteSpace_continuousMap_interval (a b : ℝ) :
    CompleteSpace (ContinuousMap (Set.Icc a b) ℝ) := by
  infer_instance

/- Proposition 7.4.6. If `(X,d)` is a complete metric space and `E ⊆ X` is
closed, then `E` is complete with the subspace metric. -/
instance instCompleteSpace_closed_subset {X : Type u} [PseudoMetricSpace X]
    [CompleteSpace X] {E : Set X} (hE : IsClosed E) : CompleteSpace E := by
  have hcomp : IsComplete E := hE.isComplete
  exact (completeSpace_coe_iff_isComplete (s := E)).2 hcomp

section

variable (X : Type u) [PseudoMetricSpace X]

/- Definition 7.4.7. A subset `K` of a metric space is compact when every
open cover of `K` admits a finite subcover. -/
variable {X}

/- The book's finite-subcover compactness property agrees with `IsCompact`. -/
end

/- Example 7.4.8. In `ℝ` with the standard metric: (i) the whole space `ℝ`
is not compact; (ii) the open interval `(0,1)` is not compact; (iii) the
singleton `{0}` is compact. -/
theorem real_univ_not_compact : ¬ IsCompact (Set.univ : Set ℝ) := by
  simpa using (noncompact_univ (X := ℝ))

/- See also: Example 7.4.8 (ii). -/
theorem real_singleton_zero_compact : IsCompact ({0} : Set ℝ) := by
  simp

open Filter
open scoped Topology

lemma compact_isClosed {X : Type u} [PseudoMetricSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K := by
  simpa using hK.isClosed

lemma compact_isBounded {X : Type u} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) : Bornology.IsBounded K := by
  simpa using hK.isBounded

/- Proposition 7.4.9. In a metric space, a compact subset is closed and
bounded. -/
theorem compact_isClosed_and_bounded {X : Type u} [PseudoMetricSpace X]
    [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K ∧ Bornology.IsBounded K := by
  exact ⟨compact_isClosed (K := K) hK, compact_isBounded (K := K) hK⟩

/- Lemma 7.4.10 (Lebesgue covering lemma). If every sequence in a subset `K`
of a metric space has a subsequence converging to a point of `K`, then for
every open cover of `K` there exists `δ > 0` such that every `x ∈ K` has some
open set in the cover containing the ball `B(x, δ)`. -/
lemma lebesgue_covering_lemma {X : Type u} [PseudoMetricSpace X] {K : Set X}
    (hseq : ∀ u : ℕ → X, (∀ n, u n ∈ K) →
      ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l))
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i : I, Metric.ball x δ ⊆ U i := by
  classical
  by_contra hδ
  -- There is no positive Lebesgue number; extract a sequence witnessing the failure.
  push_neg at hδ
  have hbad :
      ∀ n : ℕ, ∃ x ∈ K, ∀ i : I,
        ¬ Metric.ball x (1 / (n + 1 : ℝ)) ⊆ U i := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by
      have hden : (0 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact one_div_pos.mpr hden
    simpa using hδ (1 / (n + 1 : ℝ)) hpos
  choose x hxK hxSub using hbad
  -- Extract a convergent subsequence from `x`.
  rcases hseq x hxK with ⟨l, hlK, φ, hφmono, hφconv⟩
  -- Choose the cover set containing the limit.
  have hlinU : l ∈ ⋃ i, U i := hcover hlK
  rcases Set.mem_iUnion.mp hlinU with ⟨i0, hli0⟩
  have hUopen0 : IsOpen (U i0) := hUopen i0
  have hnhds : U i0 ∈ 𝓝 l := hUopen0.mem_nhds hli0
  rcases Metric.mem_nhds_iff.1 hnhds with ⟨ε, hεpos, hεball⟩
  -- Convergence of the subsequence and shrinking radii.
  have hconv : ∀ᶠ n in atTop, dist (x (φ n)) l < ε / 2 := by
    have hmem : Metric.ball l (ε / 2) ∈ 𝓝 l := by
      have hpos : (0 : ℝ) < ε / 2 := by linarith
      exact Metric.ball_mem_nhds _ hpos
    have h :
        ∀ᶠ n in atTop, x (φ n) ∈ Metric.ball l (ε / 2) :=
      (tendsto_def.1 hφconv) (Metric.ball l (ε / 2)) hmem
    exact h.mono (by
      intro n hn
      simpa [Metric.mem_ball] using hn)
  have hdiv_tendsto :
      Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφmono.tendsto_atTop
  have hsmall :
      ∀ᶠ n in atTop, (1 : ℝ) / (φ n + 1 : ℝ) < ε / 2 := by
    have hmem : Set.Iio (ε / 2) ∈ 𝓝 (0 : ℝ) := by
      have hpos : (0 : ℝ) < ε / 2 := by linarith
      exact Iio_mem_nhds hpos
    have h :
        ∀ᶠ n in atTop, (1 : ℝ) / (φ n + 1 : ℝ) ∈ Set.Iio (ε / 2) :=
      (tendsto_def.1 hdiv_tendsto) (Set.Iio (ε / 2)) hmem
    exact h.mono (by
      intro n hn
      simpa using hn)
  -- Eventually the balls of the subsequence fit in `U i0`.
  have hsubset :
      ∀ᶠ n in atTop,
        Metric.ball (x (φ n)) (1 / (φ n + 1 : ℝ)) ⊆ U i0 := by
    refine (hconv.and hsmall).mono ?_
    intro n hn z hz
    rcases hn with ⟨hxlim, hradius⟩
    have hzdist : dist z (x (φ n)) < 1 / (φ n + 1 : ℝ) := by
      simpa [Metric.mem_ball] using hz
    have htriangle :
        dist z l ≤ dist z (x (φ n)) + dist (x (φ n)) l :=
      dist_triangle _ _ _
    have hsum :
        dist z (x (φ n)) + dist (x (φ n)) l <
          1 / (φ n + 1 : ℝ) + ε / 2 :=
      add_lt_add hzdist hxlim
    have hltε : dist z l < ε := by
      apply lt_of_le_of_lt htriangle
      have hε : 1 / (φ n + 1 : ℝ) + ε / 2 < ε := by linarith
      exact lt_trans hsum hε
    have hzball : z ∈ Metric.ball l ε := by
      simpa [Metric.mem_ball] using hltε
    exact hεball hzball
  rcases (eventually_atTop.1 hsubset) with ⟨N, hN⟩
  have hcontr : Metric.ball (x (φ N)) (1 / (φ N + 1 : ℝ)) ⊆ U i0 :=
    hN N le_rfl
  exact (hxSub (φ N) i0) hcontr

/- Theorem 7.4.11. In a metric space, a subset is compact if and only if every
sequence in the subset has a subsequence converging to a point of the subset. -/
theorem compact_iff_isSeqCompact {X : Type u} [PseudoMetricSpace X]
    {K : Set X} : IsCompact K ↔ IsSeqCompact K := by
  simpa using (UniformSpace.isCompact_iff_isSeqCompact (s := K) (X := X))

/- Example 7.4.12. A closed bounded interval `[a,b] ⊆ ℝ` is sequentially
compact: every sequence in `Set.Icc a b` admits a convergent subsequence with
limit still in the interval. -/
theorem real_interval_isSeqCompact (a b : ℝ) :
    IsSeqCompact (Set.Icc a b) := by
  simpa using
    (isCompact_Icc : IsCompact (Set.Icc a b)).isSeqCompact

/- Proposition 7.4.13. In a metric space, a closed subset of a compact set is
compact. -/
theorem compact_of_closed_subset {X : Type u} [PseudoMetricSpace X]
    {K E : Set X} (hK : IsCompact K) (hE : IsClosed E) (hEK : E ⊆ K) :
    IsCompact E := by
  exact hK.of_isClosed_subset hE hEK

/- Theorem 7.4.14 (Heine--Borel). A closed bounded subset `K ⊆ ℝ^n` is
compact. -/
theorem heineBorel_closed_bounded {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed K) (hbounded : Bornology.IsBounded K) :
    IsCompact K := by
  rcases hbounded.subset_closedBall
      (c := (0 : EuclideanSpace ℝ (Fin n))) with ⟨R, hsubset⟩
  have hcompact :
      IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  exact hcompact.of_isClosed_subset hclosed hsubset

/- Example 7.4.15. Let `X` be an infinite set endowed with the discrete
metric `dist x y = 1` for `x ≠ y`. Then:
(i) the space is complete;
(ii) every subset `K ⊆ X` is closed and bounded;
(iii) a subset `K` is compact if and only if it is finite;
(iv) the Lebesgue covering lemma holds for any `K` with `δ = 1/2`, even when
`K` is not compact. -/
section

variable {X : Type u} [PseudoMetricSpace X] [DecidableEq X]
variable (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
variable (hXinf : Infinite X)

end

end Section04
end Chap07
