module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.CountablyCompact
public import ReasLib.Analysis.MetricSpace.Bounded
public import ReasLib.Analysis.MetricSpace.Compact
public import ReasLib.Topology.Compact.Basic
public import ReasLib.Analysis.MetricSpace.Discrete

@[expose] public section

universe u

section Chap01
section Section05

/- Definition 1.21: A subset `X ⊆ ℝ` is sequentially compact if every sequence in `X` has a
convergent subsequence whose limit belongs to `X`. -/
#check (IsSeqCompact : Set ℝ → Prop)

/- Theorem 1.5 (Heine--Borel theorem on `ℝ`): For `X ⊆ ℝ`, the following are equivalent:
    (i) `X` is closed and bounded.
    (ii) Every sequence `(x_n)` in `X` has a subsequence `(x_{n_k})` converging to a limit `x ∈ X`. -/
#check (Metric.isClosed_bounded_iff_isSeqCompact :
  ∀ X : Set ℝ, (IsClosed X ∧ Bornology.IsBounded X) ↔ IsSeqCompact X)

section MetricPresentations

variable (X : Type u) [MetricSpace X]

/- Definition 1.22 (Compactness): A metric space `(X,d)` is compact if every sequence `(x_n)` in
`X` has a strictly increasing `k : ℕ → ℕ` and a point `x ∈ X` with `d (x_{k(n)}) x → 0`. A subset
`Y ⊆ X` is compact in `X` if the induced metric on `Y` is compact. -/
#check (SeqCompactSpace X : Prop)
#check (IsSeqCompact : Set X → Prop)
#check (isSeqCompact_iff_seqCompactSpace :
  ∀ {Y : Set X}, IsSeqCompact Y ↔ SeqCompactSpace Y)

/- Definition 1.23 (Bounded sets): In a metric space `(X,d)`, a subset `Y` is bounded if there
exist `x ∈ X` and `r ∈ ℝ` with `0 ≤ r < ∞` such that `Y ⊆ B(x,r) = {y ∈ X : d(x,y) < r}`. The
metric space `(X,d)` is bounded if the set `X` is bounded. -/
#check (Metric.empty_or_subset_ball_iff_isBounded :
  ∀ Y : Set X,
    (Y = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ Y ⊆ Metric.ball x r) ↔ Bornology.IsBounded Y)
#check (BoundedSpace X : Prop)
#check (Bornology.isBounded_univ :
  Bornology.IsBounded (Set.univ : Set X) ↔ BoundedSpace X)

/- Definition 1.24: In a metric space `(X,d)`, a subset `K ⊆ X` is compact if every open cover
of `K` has a finite subcover; i.e. for every family of open sets `(U_i)_{i ∈ I}` in `X` with
`K ⊆ ⋃ i, U_i`, there exist indices `i₁, …, iₙ ∈ I` such that
`K ⊆ U_{i₁} ∪ … ∪ U_{iₙ}`. -/
#check (IsCompact : Set X → Prop)
#check (isCompact_iff_finite_subcover :
  ∀ {K : Set X}, IsCompact K ↔
    ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      (K ⊆ ⋃ i, U i) → ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, U i)

end MetricPresentations

section TopologicalPresentation

variable (Y : Type u) [TopologicalSpace Y]

/- Definition 1.25 (Compactness via open covers): A topological space `Y` is compact if every
open cover of `Y` has a finite subcover. -/
#check (CompactSpace Y : Prop)
#check (isCompact_iff_finite_subcover (s := (Set.univ : Set Y)) :
  IsCompact (Set.univ : Set Y) ↔
    ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
      (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i)
#check (isCompact_univ_iff : IsCompact (Set.univ : Set Y) ↔ CompactSpace Y)

end TopologicalPresentation

section MetricResults

variable (X : Type*) [MetricSpace X]

/- Definition 1.26: A metric space `(X,d)` is totally bounded if for every `ε > 0` there exist
`n ∈ ℕ` and points `x^(1), …, x^(n) ∈ X` such that `X = ⋃_{i=1}^n B(x^(i), ε)`. -/
#check (TotallyBounded (Set.univ : Set X) : Prop)
#check (Metric.totallyBounded_iff (s := (Set.univ : Set X)) :
  TotallyBounded (Set.univ : Set X) ↔
    ∀ ε > 0, ∃ t : Set X, t.Finite ∧
      (Set.univ : Set X) ⊆ ⋃ x ∈ t, Metric.ball x ε)

/- Proposition 1.28: A compact metric space is complete and bounded. -/
#check (SeqCompactSpace.complete_and_bounded X :
  SeqCompactSpace X → CompleteSpace X ∧ BoundedSpace X)

/- Theorem 1.6: (Compact subsets of metric spaces are closed and bounded) Let `(X,d)` be a metric
space and let `Y ⊆ X` be compact. Then: (i) `Y` is closed in `X`. (ii) `Y` is bounded, i.e. there
exist `x₀ ∈ X` and `R > 0` such that `Y ⊆ {x ∈ X : d x x₀ ≤ R}`. -/
#check (IsSeqCompact.isClosed_and_isBounded (X := X) :
  ∀ {Y : Set X}, IsSeqCompact Y → IsClosed Y ∧ Bornology.IsBounded Y)

end MetricResults

section EuclideanPresentation

variable (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))

/- Theorem 1.7 (Heine--Borel theorem): Let `n ∈ ℕ`, and let `d` be the Euclidean metric, the
taxicab metric, or the sup norm metric on `ℝ^n`. For a set `E ⊆ ℝ^n`, the following are
equivalent: (i) `E` is compact (every open cover admits a finite subcover). (ii) `E` is closed
and bounded. -/
#check (Metric.isCompact_iff_isClosed_bounded (s := E) :
  IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E)

end EuclideanPresentation

section FiniteSubcoverPresentation

variable {X : Type*} [MetricSpace X] {Y : Set X}
  (hY : IsSeqCompact Y) {A : Type*} (V : A → Set X)
  (hV : ∀ α, IsOpen (V α)) (hcover : Y ⊆ ⋃ α, V α)

/- Theorem 1.8: Let `(X,d)` be a metric space, let `Y ⊆ X` be compact, and let `(V_α)_{α∈A}` be a
family of open subsets of `X` with `Y ⊆ ⋃ α, V α`. Then there exists a finite `F ⊆ A` such that
`Y ⊆ ⋃ α ∈ F, V α`. -/
#check (IsCompact.elim_finite_subcover hY.isCompact V hV hcover :
  ∃ F : Finset A, Y ⊆ ⋃ α ∈ F, V α)

end FiniteSubcoverPresentation

/- Theorem 1.9 (Heine--Borel property implies compactness): Let `Y` be a topological space. If
every open cover of `Y` admits a finite subcover, then `Y` is compact. -/
#check (compactSpace_of_finite_subcover :
  ∀ (Y : Type u) [TopologicalSpace Y],
    (∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
      (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) →
    CompactSpace Y)

section NestedPresentation

variable {X : Type*} [MetricSpace X]

/- Theorem 1.10: Let `(K_n)_{n∈ℕ}` be a sequence of nonempty compact subsets of a metric space
`(X,d)` such that `K_{n+1} ⊆ K_n` for all `n`. Then `⋂ n, K n` is nonempty.
Nested nonempty compact sets have nonempty intersection. -/
#check (IsCompact.nonempty_iInter_of_sequence_nonempty (X := X) :
  ∀ K : ℕ → Set X, (∀ n, IsCompact (K n)) → (∀ n, (K n).Nonempty) →
    (∀ n, K (n + 1) ⊆ K n) → (⋂ n, K n).Nonempty)

end NestedPresentation

section ShiftedNestedPresentation

variable {X : Type*} [MetricSpace X] (K : ℕ → Set X)
  (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
  (hmono : ∀ n, K (n + 1) ⊆ K n)

/- Theorem 1.11: For a metric space `(X,d)` and a nested sequence of nonempty compact subsets
`K n` with `K (n+1) ⊆ K n`, the intersection `⋂_{n=1}^∞ K_n` is nonempty. -/
#check (IsCompact.nonempty_iInter_of_sequence_nonempty (fun n => K (n + 1))
    (fun n => hKcompact (n + 1)) (fun n => hKnonempty (n + 1))
    (fun n => hmono (n + 1)) : (⋂ n, K (n + 1)).Nonempty)

end ShiftedNestedPresentation

/-- Theorem 1.12: Let `(X,d)` be a metric space.
    (a) If `Y ⊆ X` is compact and `Z ⊆ Y`, then `Z` is compact iff `Z` is closed in `Y`.
    (b) If `Y₁, …, Yₙ ⊆ X` are compact, then `⋃ i, Yᵢ` is compact.
    (c) Every finite subset of `X` (including `∅`) is compact. -/
theorem compact_basic_properties (X : Type*) [MetricSpace X] :
    (∀ (Y : Set X), IsCompact Y → ∀ (Z : Set Y), IsCompact Z ↔ IsClosed Z) ∧
      (∀ {ι : Type*} (s : Finset ι) (Y : ι → Set X),
        (∀ i ∈ s, IsCompact (Y i)) → IsCompact (⋃ i ∈ s, Y i)) ∧
      (∀ {Z : Set X}, Z.Finite → IsCompact Z) := by
  refine ⟨fun Y hY Z => hY.isCompact_iff_isClosed_subtype Z, ?_, ?_⟩
  · intro ι s Y hY
    exact s.isCompact_biUnion hY
  · intro Z hZ
    exact hZ.isCompact

section CompactPropertiesPresentation

variable {X : Type*} [MetricSpace X]

/- Theorem 1.12(a): In a compact subset `Y` of a metric space, `Z ⊆ Y` is compact iff it is
closed in `Y`. -/
#check (IsCompact.isCompact_iff_isClosed_subtype (X := X) :
  ∀ {Y : Set X}, IsCompact Y → ∀ Z : Set Y, IsCompact Z ↔ IsClosed Z)

/- Theorem 1.12(b): A finite union of compact subsets is compact. -/
#check (Finset.isCompact_biUnion (X := X) :
  ∀ {ι : Type*} (s : Finset ι) {Y : ι → Set X},
    (∀ i ∈ s, IsCompact (Y i)) → IsCompact (⋃ i ∈ s, Y i))

/- Theorem 1.12(c): Every finite subset of a metric space is compact. -/
#check (Set.Finite.isCompact (X := X) : ∀ {Z : Set X}, Z.Finite → IsCompact Z)

/- Theorem 1.13 (Equivalence of sequential compactness and open cover compactness): Let `(X,d)`
be a metric space. The following are equivalent: (i) every sequence in `X` has a convergent
subsequence; (ii) every open cover of `X` has a finite subcover. -/
#check (compactSpace_iff_seqCompactSpace (X := X) : CompactSpace X ↔ SeqCompactSpace X)
-- The canonical equivalence presents the two properties in the reverse order.

end CompactPropertiesPresentation

-- The alternate metric is explicit throughout these two integer examples.
#check (discreteMetric_apply (X := ℤ) :
  ∀ m n : ℤ, discreteMetric m n =
    @ite ℝ (m = n) (Classical.decEq (α := ℤ) m n) 0 1)
#check (discreteMetric_self (X := ℤ) : ∀ m : ℤ, discreteMetric m m = 0)
#check (discreteMetric_comm (X := ℤ) :
  ∀ m n : ℤ, discreteMetric m n = discreteMetric n m)
#check (discreteMetric_triangle (X := ℤ) :
  ∀ m n k : ℤ, discreteMetric m k ≤ discreteMetric m n + discreteMetric n k)
#check (discreteMetric_eq_zero_iff (X := ℤ) :
  ∀ m n : ℤ, discreteMetric m n = 0 ↔ m = n)
#check (discreteMetricSpace ℤ : MetricSpace ℤ)
#check (discreteMetricSpace_dist (X := ℤ) :
  ∀ m n : ℤ, @dist ℤ (discreteMetricSpace ℤ).toPseudoMetricSpace.toDist m n =
    discreteMetric m n)

/- Proposition 1.29: Let `(X,d)` be a metric space and equip `ℤ` with the discrete metric
`d(m,n)=1` when `m ≠ n` (and `0` otherwise). Then `ℤ` is complete and bounded, but not compact. -/
#check (discreteMetricSpace_complete_bounded_not_compact ℤ :
  @CompleteSpace ℤ (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace ∧
    @BoundedSpace ℤ (discreteMetricSpace ℤ).toPseudoMetricSpace.toBornology ∧
    ¬ @CompactSpace ℤ
      (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)

/- Proposition 1.36: [Heine-Borel fails for discrete metric on `ℤ`]
In the discrete metric on `ℤ`, the set `ℤ` is closed and bounded, but not compact.
In the discrete metric on `ℤ`, the whole space is closed and bounded but not compact. -/
#check (discreteMetricSpace_closed_bounded_not_compact ℤ :
  @IsClosed ℤ
        (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Set.univ ∧
      @Bornology.IsBounded ℤ (discreteMetricSpace ℤ).toPseudoMetricSpace.toBornology Set.univ ∧
      ¬ @IsCompact ℤ
        (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Set.univ)

end Section05
end Chap01

end

/- Source compactness interfaces, scoped to coexist with the recovery adapters. -/
@[expose] public section

namespace TaoCompactness

def IsBoundedSubset {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  Y = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ Y ⊆ Metric.ball x r

lemma isBoundedSpace_iff_isBounded_univ (X : Type*) [MetricSpace X] :
    BoundedSpace X ↔ IsBoundedSubset (X:=X) (Set.univ : Set X) :=
  Bornology.isBounded_univ.symm.trans
    (Metric.empty_or_subset_ball_iff_isBounded Set.univ).symm

theorem compactSubset_closed_and_bounded_prop {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsSeqCompact Y) : IsClosed Y ∧ IsBoundedSubset (X := X) Y := by
  obtain ⟨hc, hb⟩ := hY.isClosed_and_isBounded
  exact ⟨hc, (Metric.empty_or_subset_ball_iff_isBounded Y).mpr hb⟩

theorem compactSubset_finite_subcover {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsSeqCompact Y) {A : Type*} (V : A → Set X)
    (hV : ∀ α, IsOpen (V α)) (hcover : Y ⊆ ⋃ α, V α) :
    ∃ F : Finset A, Y ⊆ ⋃ α ∈ F, V α :=
  hY.isCompact.elim_finite_subcover V hV hcover

theorem nested_compact_inter_nonempty_from_one_prop {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K (n + 1)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty (fun n => K (n + 1))
    (fun n => hKcompact (n + 1)) (fun n => hKnonempty (n + 1))
    (fun n => hmono (n + 1))

theorem int_discrete_closed_bounded_not_compact :
    @IsClosed ℤ
        (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Set.univ ∧
      @IsBoundedSubset ℤ (discreteMetricSpace ℤ) Set.univ ∧
      ¬ @IsCompact ℤ
        (discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Set.univ := by
  obtain ⟨hc, hb, hnc⟩ := discreteMetricSpace_closed_bounded_not_compact ℤ
  exact ⟨hc,
    (@Metric.empty_or_subset_ball_iff_isBounded ℤ
      (discreteMetricSpace ℤ).toPseudoMetricSpace Set.univ).mpr hb, hnc⟩

end TaoCompactness

end
