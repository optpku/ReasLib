module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import ReasLib.Analysis.MetricSpace.Compact
public import ReasLib.Analysis.MetricSpace.Discrete

@[expose] public section

universe u v

section Chap07
section Section04

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

/-- Definition 7.4.1. A sequence `{xₙ}` in a metric space is Cauchy when for
every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) (xₖ) < ε` for all
`n, k ≥ M`. -/
def MetricCauchySequence (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → dist (x n) (x k) < ε

variable {X}

/-- The book's notion of a Cauchy sequence agrees with the standard filter
based definition in mathlib. -/
theorem metricCauchySequence_iff_cauchySeq (x : ℕ → X) :
    MetricCauchySequence (X := X) x ↔ CauchySeq x := by
  -- mathlib's `Metric.cauchySeq_iff` uses the same epsilon-tail formulation
  -- as the book's definition.
  constructor
  · intro hx
    refine (Metric.cauchySeq_iff (u := x)).2 ?_
    intro ε hε
    rcases hx ε hε with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro m hm n hn
    exact hM hm hn
  · intro hx ε hε
    rcases (Metric.cauchySeq_iff (u := x)).1 hx ε hε with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n k hn hk
    exact hM n hn k hk

/-- Proposition 7.4.2. A sequence in a metric space that converges to a point
is Cauchy. -/
lemma metricCauchySequence_of_tendsto {x : ℕ → X} {l : X}
    (hx : Tendsto x atTop (nhds l)) : MetricCauchySequence (X := X) x := by
  -- A convergent sequence is Cauchy in the filter sense.
  have hxSeq : CauchySeq x := by
    simpa [CauchySeq] using
      (Filter.Tendsto.cauchy_map (f := x) (l := atTop) hx)
  exact (metricCauchySequence_iff_cauchySeq (X := X) x).2 hxSeq

end

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

/-- Definition 7.4.3. A metric space is complete (Cauchy-complete) when every
Cauchy sequence converges to a point of the space. -/
def metricCauchyCompleteSpace : Prop :=
  ∀ x : ℕ → X, MetricCauchySequence (X := X) x → ∃ l : X, Tendsto x atTop (nhds l)

/-- The book's sequential notion of completeness is equivalent to the standard
`CompleteSpace` typeclass in mathlib. -/
theorem metricCauchyCompleteSpace_iff_completeSpace :
    metricCauchyCompleteSpace (X := X) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine UniformSpace.complete_of_cauchySeq_tendsto ?hseq
    intro u hu
    rcases h u ((metricCauchySequence_iff_cauchySeq (X := X) u).2 hu) with ⟨l, hl⟩
    exact ⟨l, hl⟩
  · intro hcomplete u hu
    have hseq : CauchySeq u :=
      (metricCauchySequence_iff_cauchySeq (X := X) u).1 hu
    rcases @cauchySeq_tendsto_of_complete X ℕ _ _ hcomplete u hseq with ⟨l, hl⟩
    exact ⟨l, hl⟩

end

/-- Proposition 7.4.4 (sequential version). Every Cauchy sequence in
`ℝ^n` converges. -/
lemma metricCauchyCompleteSpace_euclideanSpace (n : ℕ) :
    metricCauchyCompleteSpace (X := EuclideanSpace ℝ (Fin n)) := by
  -- Follows from the equivalence and the standard completeness instance.
  exact
    (metricCauchyCompleteSpace_iff_completeSpace
      (X := EuclideanSpace ℝ (Fin n))).2 inferInstance

section

variable (n : ℕ) (a b : ℝ)

/- Proposition 7.4.4. The Euclidean space `ℝ^n` with its standard metric is
complete. -/
#check (PiLp.completeSpace 2 (fun _ : Fin n => ℝ) :
  CompleteSpace (EuclideanSpace ℝ (Fin n)))

/- Proposition 7.4.5. The metric space of continuous real-valued functions on
the closed interval `[a,b]`, equipped with the uniform norm metric, is
complete. -/
#check (ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace :
  CompleteSpace (ContinuousMap (Set.Icc a b) ℝ))

end

section

variable {X : Type u} [PseudoMetricSpace X] [CompleteSpace X]
variable {E : Set X} (hE : IsClosed E)

/- Proposition 7.4.6. If `(X,d)` is a complete metric space and `E ⊆ X` is
closed, then `E` is complete with the subspace metric. -/
#check (IsClosed.completeSpace_coe (hs := hE) : CompleteSpace E)

end

section

variable (X : Type u) [PseudoMetricSpace X]

/-- Definition 7.4.7. A subset `K` of a metric space is compact when every
open cover of `K` admits a finite subcover. -/
def compactCoverProperty (K : Set X) : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i

variable {X}

/-- The book's finite-subcover compactness property agrees with `IsCompact`. -/
theorem compactCoverProperty_iff_isCompact {K : Set X} :
    compactCoverProperty (X := X) K ↔ IsCompact K := by
  classical
  simpa [compactCoverProperty] using
    (isCompact_iff_finite_subcover (s := K)).symm

end

/- Example 7.4.8. In `ℝ` with the standard metric: (i) the whole space `ℝ`
is not compact; (ii) the open interval `(0,1)` is not compact; (iii) the
singleton `{0}` is compact. -/
#check (noncompact_univ ℝ : ¬ IsCompact (Set.univ : Set ℝ))

/-- See also: Example 7.4.8 (ii). -/
theorem real_Ioo_zero_one_not_compact : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have hclosed : IsClosed (Set.Ioo (0 : ℝ) 1) := h.isClosed
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    have hclosure :
        closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
      simpa using
        (closure_Ioo (a := (0 : ℝ)) (b := 1)
          (zero_ne_one : (0 : ℝ) ≠ 1))
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    exact hclosure ▸ hmem
  have hnot : (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by simp
  exact hnot (hclosed.closure_subset h0)

/- Example 7.4.8 (iii). The singleton `{0}` is compact. -/
#check (isCompact_singleton : IsCompact ({0} : Set ℝ))

open Filter
open scoped Topology

section

variable {X : Type u} [PseudoMetricSpace X] {K E : Set X}

/- The closedness component formerly presented as compact_isClosed. -/
#check (IsCompact.isClosed : [T2Space X] → IsCompact K → IsClosed K)

/- The boundedness component formerly presented as compact_isBounded. -/
#check (IsCompact.isBounded : IsCompact K → Bornology.IsBounded K)

/- Proposition 7.4.9. In a metric space, a compact subset is closed and
bounded. -/
#check (IsCompact.isClosed_and_isBounded :
  [T2Space X] → IsCompact K → IsClosed K ∧ Bornology.IsBounded K)

/- Lemma 7.4.10 (Lebesgue covering lemma). If every sequence in a subset `K`
of a metric space has a subsequence converging to a point of `K`, then for
every open cover of `K` there exists `δ > 0` such that every `x ∈ K` has some
open set in the cover containing the ball `B(x, δ)`. -/
#check (IsSeqCompact.lebesgue_number_lemma :
  (∀ u : ℕ → X, (∀ n, u n ∈ K) →
    ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l)) →
  ∀ {I : Type v} (U : I → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∃ δ > 0, ∀ x ∈ K, ∃ i : I, Metric.ball x δ ⊆ U i)

/- Theorem 7.4.11. In a metric space, a subset is compact if and only if every
sequence in the subset has a subsequence converging to a point of the subset. -/
#check (isCompact_iff_isSeqCompact : IsCompact K ↔ IsSeqCompact K)

end

section

variable (a b : ℝ)

/- Example 7.4.12. A closed bounded interval `[a,b] ⊆ ℝ` is sequentially
compact: every sequence in `Set.Icc a b` admits a convergent subsequence with
limit still in the interval. -/
#check (IsCompact.isSeqCompact isCompact_Icc : IsSeqCompact (Set.Icc a b))

end

section

variable {X : Type u} [PseudoMetricSpace X] {K E : Set X}

/- Proposition 7.4.13. In a metric space, a closed subset of a compact set is
compact. -/
#check (IsCompact.of_isClosed_subset :
  IsCompact K → IsClosed E → E ⊆ K → IsCompact E)

end

section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/- Theorem 7.4.14 (Heine--Borel). A closed bounded subset `K ⊆ ℝ^n` is
compact. -/
#check (Metric.isCompact_of_isClosed_isBounded :
  IsClosed K → Bornology.IsBounded K → IsCompact K)

end

/-! Example 7.4.15. Let `X` be an infinite set endowed with the discrete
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

/- The distance characterization formerly presented as discreteMetric_dist_lt_one_iff_eq. -/
#check (discreteMetric_dist_lt_one_iff_eq hdiscrete :
  ∀ {x y : X}, dist x y < 1 ↔ x = y)

/- The ball equation formerly presented as discreteMetric_ball_eq_singleton. -/
#check (discreteMetric_ball_eq_singleton hdiscrete :
  ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 1 → Metric.ball x r = ({x} : Set X))

/- The stabilization result formerly presented as discreteMetric_cauchySeq_eventually_const. -/
#check (discreteMetric_cauchySeq_eventually_const hdiscrete :
  ∀ u : ℕ → X, CauchySeq u → ∃ x0, u =ᶠ[atTop] fun _ => x0)

/- Example 7.4.15 (i). The discrete metric space is complete. -/
#check (discreteMetric_complete hdiscrete : CompleteSpace X)

/- Example 7.4.15 (ii). Every subset is closed and bounded. -/
#check (discreteMetric_closed_and_bounded hdiscrete hXinf :
  ∀ K : Set X, IsClosed K ∧ Bornology.IsBounded K)

/- Example 7.4.15 (iii). A subset is compact if and only if it is finite. -/
#check (discreteMetric_compact_iff_finite hdiscrete :
  ∀ K : Set X, IsCompact K ↔ Set.Finite K)

/- Example 7.4.15 (iv). The Lebesgue covering conclusion holds with radius one half. -/
#check (discreteMetric_lebesgue_covering hdiscrete :
  ∀ (K : Set X) {I : Type v} (U : I → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∀ x ∈ K, ∃ i : I, Metric.ball x (1 / 2 : ℝ) ⊆ U i)

end

end Section04
end Chap07
