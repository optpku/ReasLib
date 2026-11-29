module

public import ReasLib.MeasureTheory.Measure.AddContent.Restriction
import ReasLib.MeasureTheory.OuterMeasure.Induced
import ReasLib.MeasureTheory.SetSemiring
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

public section

open Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

universe u

variable {Ω : Type u}

/-- Data of a countable pairwise disjoint semiring cover of `A` whose excess over `A` has
`μ`-measure less than `ENNReal.ofReal ε`. -/
structure DisjointSemiringCoverApproximation
    (𝒜 : Set (Set Ω)) (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (A : Set Ω) (ε : ℝ) where
  cover : ℕ → Set Ω
  cover_mem : ∀ n, cover n ∈ 𝒜
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (cover i) (cover j))
  subset_iUnion : A ⊆ ⋃ n, cover n
  measure_diff_lt : μ ((⋃ n, cover n) \ A) < ENNReal.ofReal ε

/-- A disjoint semiring decomposition of a cover has the same containment and excess bound
as the original cover. -/
@[expose] def DisjointSemiringCoverApproximation.ofUnionEq
    {𝒜 : Set (Set Ω)} {μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜)}
    {A : Set Ω} {ε : ℝ} {c : ℕ → Set Ω} (d : ℕ → Set Ω)
    (hd_mem : ∀ n, d n ∈ 𝒜) (hd_disjoint : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (hd_union : (⋃ n, d n) = ⋃ n, c n) (hsub : A ⊆ ⋃ n, c n)
    (hexcess : μ ((⋃ n, c n) \ A) < ENNReal.ofReal ε) :
    DisjointSemiringCoverApproximation 𝒜 μ A ε where
  cover := d
  cover_mem := hd_mem
  pairwise_disjoint := hd_disjoint
  subset_iUnion := by simpa only [hd_union] using hsub
  measure_diff_lt := by simpa only [hd_union] using hexcess

/-- Data of a finite pairwise disjoint semiring approximation to `A` whose symmetric-difference
measure is less than `ENNReal.ofReal ε`. -/
structure FiniteDisjointSemiringApproximation
    (𝒜 : Set (Set Ω)) (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (A : Set Ω) (ε : ℝ) where
  size : ℕ
  cover : Fin size → Set Ω
  cover_mem : ∀ i, cover i ∈ 𝒜
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (cover i) (cover j))
  measure_symmDiff_lt : μ (A ∆ ⋃ i, cover i) < ENNReal.ofReal ε

/-- A finite partition of an approximating set into semiring members gives an approximation
indexed by the number of parts, with the same symmetric-difference bound. -/
@[expose] noncomputable def FiniteDisjointSemiringApproximation.ofFinpartition
    {𝒜 : Set (Set Ω)} {μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜)}
    {A t : Set Ω} {ε : ℝ} (P : Finpartition t) (hP_parts : ↑P.parts ⊆ 𝒜)
    (hsymmDiff_lt : μ (A ∆ t) < ENNReal.ofReal ε) :
    FiniteDisjointSemiringApproximation 𝒜 μ A ε := by
  let e : P.parts ≃ Fin P.parts.card := P.parts.equivFin
  have hcover_mem (i : Fin P.parts.card) : (((e.symm i : P.parts) : Set Ω)) ∈ 𝒜 := by
    exact hP_parts (e.symm i).property
  have hcover_disjoint :
      Pairwise (fun i j : Fin P.parts.card ↦
        Disjoint (((e.symm i : P.parts) : Set Ω)) (((e.symm j : P.parts) : Set Ω))) := by
    -- Distinct parts of a finpartition are disjoint.
    intro i j hij
    exact P.disjoint (e.symm i).property (e.symm j).property
      (by simpa using e.symm.injective.ne hij)
  have hcover_union : (⋃ i : Fin P.parts.card, (((e.symm i : P.parts) : Set Ω))) = t := by
    -- Reindex the partition parts by Fin.
    have hparts_union : (⋃ s ∈ P.parts, s) = t := by
      simpa [Finset.sup_set_eq_biUnion] using P.sup_parts
    ext x
    constructor
    · intro hx
      have hx' : x ∈ ⋃ s ∈ P.parts, s := by
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        exact mem_iUnion.2
          ⟨((e.symm i : P.parts) : Set Ω), mem_iUnion.2 ⟨(e.symm i).property, hxi⟩⟩
      exact hparts_union ▸ hx'
    · intro hx
      have hx' : x ∈ ⋃ s ∈ P.parts, s := hparts_union.symm ▸ hx
      rcases mem_iUnion.mp hx' with ⟨s, hs⟩
      rcases mem_iUnion.mp hs with ⟨hsP, hxs⟩
      exact mem_iUnion.2 ⟨e ⟨s, hsP⟩, by simpa [e] using hxs⟩
  refine ⟨P.parts.card, fun i ↦ ((e.symm i : P.parts) : Set Ω), hcover_mem,
    hcover_disjoint, ?_⟩
  simpa only [hcover_union] using hsymmDiff_lt

/-- After truncating an approximation `t` to a set `U`, the new
symmetric difference with `A` is controlled by the discarded tail `A \ U` together with the error
inside `U`. -/
private lemma symmDiff_inter_subset_union_symmDiff_inter (A t U : Set Ω) :
    A ∆ (t ∩ U) ⊆ (A \ U) ∪ ((A ∩ U) ∆ (t ∩ U)) := by
  -- We split according to whether a point lies in the truncation set `U`.
  intro x hx
  by_cases hxU : x ∈ U
  · -- Inside `U`, the symmetric difference is exactly the local error on `A ∩ U`.
    simp [Set.symmDiff_def, hxU] at hx ⊢
    exact hx
  · -- Outside `U`, only the discarded part of `A` can contribute.
    simp [Set.symmDiff_def, hxU] at hx ⊢
    exact hx

/-- A generated-measurable set `A` of finite mass for a measure with finite spanning sets in
a semiring has a countable semiring cover of total mass less than `μ A + ENNReal.ofReal ε`
for each positive `ε`. -/
lemma exists_semiring_cover_tsum_lt {𝒜 : Set (Set Ω)}
    (h𝒜 : IsSetSemiring 𝒜) (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hσ : μ.FiniteSpanningSetsIn 𝒜) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom 𝒜] A) (hμA : μ A < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℕ → Set Ω, (∀ n, s n ∈ 𝒜) ∧ A ⊆ ⋃ n, s n ∧
      ∑' n, μ (s n) < μ A + ENNReal.ofReal ε := by
  classical
  let m := Measure.toSemiringAddContent h𝒜 μ
  have hm_sigma : m.IsSigmaSubadditive := Measure.toSemiringAddContent_isSigmaSubadditive h𝒜 μ
  have houter_eq : inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty A = μ A :=
    AddContent.inducedOuterMeasure_eq_measure_of_measurable h𝒜 m hm_sigma μ
      (Measure.toSemiringAddContent_measure_eq h𝒜 μ hσ).symm hA
  have hlt :
      inducedOuterMeasure (fun s hs ↦ m s) h𝒜.empty_mem addContent_empty A
        < μ A + ENNReal.ofReal ε := by
    -- The positive error budget lets us choose a cover below `μ A + ε`.
    rw [houter_eq]
    exact ENNReal.lt_add_right hμA.ne ((ENNReal.ofReal_ne_zero_iff).2 hε)
  rw [inducedOuterMeasure_eq_iInf_coverings (P := fun t ↦ t ∈ 𝒜)
    (fun t _ ↦ m t) h𝒜.empty_mem addContent_empty A] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  rcases hlt with ⟨s, hs_mem, hsub, hs_lt⟩
  exact ⟨s, hs_mem, hsub, by simpa only [m, Measure.toSemiringAddContent_apply] using hs_lt⟩

/-- A near-minimal semiring cover of a finite-measure measurable set has
small excess over the set itself. -/
private lemma exists_semiring_cover_measure_diff_lt_of_measurable_of_lt_top {𝒜 : Set (Set Ω)}
    (h𝒜 : IsSetSemiring 𝒜) (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hσ : μ.FiniteSpanningSetsIn 𝒜) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom 𝒜] A) (hμA : μ A < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℕ → Set Ω, (∀ n, s n ∈ 𝒜) ∧ A ⊆ ⋃ n, s n ∧
      μ ((⋃ n, s n) \ A) < ENNReal.ofReal ε := by
  obtain ⟨s, hs_mem, hsub, hsum_lt⟩ :=
    exists_semiring_cover_tsum_lt h𝒜 μ hσ hA hμA ε hε
  have hUnion_meas : MeasurableSet[MeasurableSpace.generateFrom 𝒜] (⋃ n, s n) := by
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (hs_mem n)
  have hUnion_eq :
      (⋃ n, s n) = A ∪ ((⋃ n, s n) \ A) := by
    -- Because the cover contains `A`, the remaining part is exactly the excess of the cover.
    ext x
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
    · intro hx
      rcases hx with hxA | hx
      · exact hsub hxA
      · exact hx.1
  have hUnion_lt : μ (⋃ n, s n) < μ A + ENNReal.ofReal ε := by
    -- The measure of the union is bounded by the total mass of the covering family.
    exact lt_of_le_of_lt (measure_iUnion_le (μ := μ) s) hsum_lt
  have hUnion_measure :
      μ (⋃ n, s n) = μ A + μ ((⋃ n, s n) \ A) := by
    -- Split the cover into the target set and the excess part.
    have hsplit :
        μ (A ∪ ((⋃ n, s n) \ A)) = μ A + μ ((⋃ n, s n) \ A) :=
      measure_union (μ := μ) disjoint_sdiff_right (hUnion_meas.diff hA)
    calc
      μ (⋃ n, s n) = μ (A ∪ ((⋃ n, s n) \ A)) := congrArg μ hUnion_eq
      _ = μ A + μ ((⋃ n, s n) \ A) := hsplit
  refine ⟨s, hs_mem, hsub, ?_⟩
  -- Cancel the finite quantity `μ A` from the previous strict inequality.
  exact (ENNReal.add_lt_add_iff_left hμA.ne).1 <| by simpa [hUnion_measure] using hUnion_lt

-- Proof sketch: decompose the sigma-finite measure into finite-measure pieces using
-- `FiniteSpanningSetsIn`, cover each measurable slice by semiring sets with arbitrarily small
-- excess using the induced outer-measure definition, then disjointify the resulting countable
-- family inside the semiring.
/-- If `A` is measurable in `σ(𝒜)` and `μ` has finite spanning sets in the semiring `𝒜`,
then `A` admits a countable pairwise disjoint cover by sets of `𝒜` whose excess over `A` has
arbitrarily small `μ`-measure. -/
theorem exists_disjoint_semiring_cover_diff_lt {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜)) (hσ : μ.FiniteSpanningSetsIn 𝒜)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.generateFrom 𝒜] A)
    (ε : ℝ) (hε : 0 < ε) :
    Nonempty (DisjointSemiringCoverApproximation 𝒜 μ A ε) := by
  classical
  -- The near-minimal-cover estimate applies to each finite-measure slice `A ∩ hσ.set n`.
  let δ : ℕ → ℝ := fun n ↦ (ε / 2) / 2 / 2 ^ n
  have hδ_pos : ∀ n, 0 < δ n := by
    intro n
    dsimp [δ]
    positivity
  have hslice :
      ∀ n, ∃ s : ℕ → Set Ω, (∀ m, s m ∈ 𝒜) ∧ A ∩ hσ.set n ⊆ ⋃ m, s m ∧
        μ ((⋃ m, s m) \ (A ∩ hσ.set n)) < ENNReal.ofReal (δ n) := by
    intro n
    -- Each slice `A ∩ hσ.set n` has finite measure because it lies inside the finite spanning set.
    refine exists_semiring_cover_measure_diff_lt_of_measurable_of_lt_top h𝒜 μ hσ
      (hA.inter (MeasurableSpace.measurableSet_generateFrom (hσ.set_mem n))) ?_ (δ n) (hδ_pos n)
    exact lt_of_le_of_lt (measure_mono (inter_subset_right : A ∩ hσ.set n ⊆ hσ.set n)) (hσ.finite n)
  choose s hs_mem hs_subset hs_diff using hslice
  let c : ℕ → Set Ω := fun k ↦ s k.unpair.1 k.unpair.2
  have hc_mem : ∀ k, c k ∈ 𝒜 := by
    intro k
    exact hs_mem k.unpair.1 k.unpair.2
  have hA_subset_c : A ⊆ ⋃ k, c k := by
    -- Each point of `A` lies in some spanning slice and then in that slice's semiring cover.
    intro x hxA
    have hx_span : x ∈ ⋃ n, hσ.set n := by simp [hσ.spanning]
    rcases mem_iUnion.mp hx_span with ⟨n, hxn⟩
    have hx_slice : x ∈ A ∩ hσ.set n := ⟨hxA, hxn⟩
    have hx_cover : x ∈ ⋃ m, s n m := hs_subset n hx_slice
    rcases mem_iUnion.mp hx_cover with ⟨m, hxm⟩
    refine mem_iUnion.2 ⟨Nat.pair n m, ?_⟩
    simpa [c, Nat.unpair_pair] using hxm
  have hdiff_subset :
      (⋃ k, c k) \ A ⊆ ⋃ n, ((⋃ m, s n m) \ (A ∩ hσ.set n)) := by
    -- A point outside `A` that lies in the flattened cover already belongs to the excess of the
    -- unique slice from which it came.
    intro x hx
    rcases mem_iUnion.mp hx.1 with ⟨k, hxk⟩
    refine mem_iUnion.2 ⟨k.unpair.1, ?_⟩
    refine ⟨?_, ?_⟩
    · exact mem_iUnion.2 ⟨k.unpair.2, by simpa [c] using hxk⟩
    · intro hxA
      exact hx.2 hxA.1
  obtain ⟨d, hd_mem, hd_disjoint, hd_union⟩ := h𝒜.exists_disjoint_iUnion_eq c hc_mem
  have hgeom_sum :
      (∑' n, ENNReal.ofReal (δ n)) = ENNReal.ofReal (ε / 2) := by
    -- The geometric error budget sums to `ε / 2`.
    have hδ_nonneg : ∀ n, 0 ≤ δ n := fun n ↦ (hδ_pos n).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hδ_nonneg (summable_geometric_two' (ε / 2))]
    simpa [δ] using congrArg ENNReal.ofReal (tsum_geometric_two' (ε / 2))
  have hExcess_le :
      μ ((⋃ k, c k) \ A) ≤ ENNReal.ofReal (ε / 2) := by
    -- Summing the slice errors bounds the total excess of the flattened cover.
    calc
      μ ((⋃ k, c k) \ A)
          ≤ μ (⋃ n, ((⋃ m, s n m) \ (A ∩ hσ.set n))) := measure_mono hdiff_subset
      _ ≤ ∑' n, μ ((⋃ m, s n m) \ (A ∩ hσ.set n)) := measure_iUnion_le (μ := μ) _
      _ ≤ ∑' n, ENNReal.ofReal (δ n) := by
            gcongr with n
            exact (hs_diff n).le
      _ = ENNReal.ofReal (ε / 2) := hgeom_sum
  have hhalf_lt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε := by
    have hreal : ε / 2 < ε := by linarith
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.2 hreal
  exact ⟨DisjointSemiringCoverApproximation.ofUnionEq d hd_mem hd_disjoint hd_union hA_subset_c
    (lt_of_le_of_lt hExcess_le hhalf_lt)⟩

-- Proof sketch: first approximate `A` in measure by a set in the ring generated by finite unions
-- of semiring members, using sigma-finiteness on `𝒜`; then rewrite that finite union as a finite
-- pairwise disjoint union of semiring sets via the semiring disjointification theorem.
/-- If `A` is measurable with finite `μ`-measure and `μ` has finite spanning sets in the
semiring `𝒜`, then `A` can be approximated in symmetric-difference measure by a finite pairwise
disjoint union of sets from `𝒜`. -/
theorem exists_finite_disjoint_semiring_symmDiff_lt
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜)) (hσ : μ.FiniteSpanningSetsIn 𝒜)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.generateFrom 𝒜] A)
    (hμA : μ A < ∞) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (FiniteDisjointSemiringApproximation 𝒜 μ A ε) := by
  classical
  let T : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Set.Iic n, hσ.set k
  have hT_mono : Monotone T := by
    -- The accumulated spanning sets are increasing by construction.
    intro m n hmn x hx
    simp only [T, mem_iUnion] at hx ⊢
    rcases hx with ⟨k, hk, hxk⟩
    exact ⟨k, le_trans hk hmn, hxk⟩
  have hT_union : (⋃ n, T n) = univ := by
    -- Every spanning-set piece appears in the corresponding accumulated union.
    ext x
    constructor
    · intro _
      simp
    · intro _
      rcases mem_iUnion.1 (show x ∈ ⋃ n, hσ.set n from by simp [hσ.spanning]) with ⟨n, hxn⟩
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [T, mem_iUnion]
      exact ⟨n, by simp, hxn⟩
  have hT_supClosure (n : ℕ) : T n ∈ supClosure 𝒜 := by
    -- A finite union of semiring pieces belongs to the ring generated by the semiring.
    have hEq : T n = Finset.sup (Set.finite_Iic n).toFinset hσ.set := by
      ext x
      simp [T]
    rw [hEq]
    refine supClosed_supClosure.finsetSup_mem (t := (Set.finite_Iic n).toFinset)
      (by simp) ?_
    intro k hk
    exact subset_supClosure (hσ.set_mem k)
  have hT_meas (n : ℕ) : MeasurableSet[MeasurableSpace.generateFrom 𝒜] (T n) :=
    measurableSet_generateFrom_of_mem_supClosure (hT_supClosure n)
  have hT_finite (n : ℕ) : μ (T n) < ∞ := by
    -- Each accumulated union has finite measure because it is a finite union of finite-measure
    -- spanning pieces.
    exact @measure_biUnion_lt_top Ω ℕ (MeasurableSpace.generateFrom 𝒜) μ
      (Set.Iic n) hσ.set (Set.finite_Iic n) (fun k _ ↦ hσ.finite k)
  have hAT_mono : Monotone (fun n ↦ A ∩ T n) := by
    -- Intersecting the increasing accumulated sequence with `A` preserves monotonicity.
    intro m n hmn
    exact inter_subset_inter_right A (hT_mono hmn)
  have hAT_tendsto := tendsto_measure_iUnion_atTop (μ := μ) hAT_mono
  have hAT_union : (⋃ n, A ∩ T n) = A := by
    -- Since the accumulated spanning sets cover the whole space, their intersections with `A`
    -- cover exactly `A`.
    ext x
    constructor
    · intro hx
      exact mem_of_mem_inter_left <| (mem_iUnion.mp hx).choose_spec
    · intro hxA
      have hxT : x ∈ ⋃ n, T n := by simp [hT_union]
      rcases mem_iUnion.mp hxT with ⟨n, hxn⟩
      exact mem_iUnion.2 ⟨n, ⟨hxA, hxn⟩⟩
  rw [hAT_union] at hAT_tendsto
  change Filter.Tendsto (fun n ↦ μ (A ∩ T n)) Filter.atTop (nhds (μ A)) at hAT_tendsto
  rw [← ENNReal.tendsto_toReal_iff
    (fun n ↦ ne_top_of_le_ne_top hμA.ne (measure_mono (inter_subset_left : A ∩ T n ⊆ A)))
    hμA.ne] at hAT_tendsto
  have hε_half : 0 < ε / 2 := by
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hAT_tendsto (ε / 2) hε_half
  have hA_tail :
      μ (A \ T N) < ENNReal.ofReal (ε / 2) := by
    -- The finite-measure truncation `A ∩ T N` captures almost all of `A`.
    have hdiff : A \ T N = A \ (A ∩ T N) := by
      ext x
      simp
    rw [hdiff]
    rw [measure_sdiff (μ := μ) (inter_subset_left : A ∩ T N ⊆ A)
      ((hA.inter (hT_meas N)).nullMeasurableSet)
      (ne_top_of_le_ne_top hμA.ne (measure_mono (inter_subset_left : A ∩ T N ⊆ A))),
      ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.sub_ne_top hμA.ne),
      ENNReal.toReal_sub_of_le (measure_mono (inter_subset_left : A ∩ T N ⊆ A)) hμA.ne]
    have hdist : dist (μ A).toReal (μ (A ∩ T N)).toReal < ε / 2 := by
      simpa [dist_comm] using hN N le_rfl
    have htoReal_le : (μ (A ∩ T N)).toReal ≤ (μ A).toReal :=
      ENNReal.toReal_mono hμA.ne (measure_mono (inter_subset_left : A ∩ T N ⊆ A))
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htoReal_le)] using hdist
  have hfinite : IsFiniteMeasure (μ.restrict (T N)) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply' (hT_meas N)] using hT_finite N
  have hcount_cover :
      ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ (μ.restrict (T N)) (⋃₀ D)ᶜ = 0 := by
    -- The original sigma-finite spanning family still covers `T N` modulo null sets after
    -- restriction.
    refine ⟨Set.range hσ.set, Set.countable_range _, ?_, ?_⟩
    · intro s hs
      rcases hs with ⟨n, rfl⟩
      exact hσ.set_mem n
    · rw [Measure.restrict_apply' (hT_meas N)]
      simp [hσ.spanning]
  obtain ⟨t, ht_mem, ht_symmDiff⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring Ω
      (MeasurableSpace.generateFrom 𝒜) (μ.restrict (T N)) hfinite 𝒜 h𝒜 hcount_cover rfl
      (A ∩ T N) (hA.inter (hT_meas N)) _
      (by positivity : 0 < ENNReal.ofReal (ε / 2))
  let t' := t ∩ T N
  have ht'_mem : t' ∈ supClosure 𝒜 :=
    h𝒜.isSetRing_supClosure.inter_mem ht_mem (hT_supClosure N)
  have ht'_symmDiff :
      μ ((A ∩ T N) ∆ t') < ENNReal.ofReal (ε / 2) := by
    -- Under the restricted finite measure, only the part of `t` inside `T N` contributes.
    have hsymm_restrict : μ ((t ∆ (A ∩ T N)) ∩ T N) < ENNReal.ofReal (ε / 2) := by
      have hsymm_restrict' := ht_symmDiff
      rw [Measure.restrict_apply' (hT_meas N)] at hsymm_restrict'
      exact hsymm_restrict'
    simpa [t', inter_symmDiff_distrib_right, inter_assoc, symmDiff_comm] using hsymm_restrict
  have hsymmDiff_lt : μ (A ∆ t') < ENNReal.ofReal ε := by
    -- Combine the approximation on the finite truncation with the discarded tail `A \ T N`.
    calc
      μ (A ∆ t')
        ≤ μ ((A \ T N) ∪ ((A ∩ T N) ∆ t')) := by
            exact measure_mono (symmDiff_inter_subset_union_symmDiff_inter A t (T N))
      _ ≤ μ (A \ T N) + μ ((A ∩ T N) ∆ t') := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            exact ENNReal.add_lt_add hA_tail ht'_symmDiff
      _ = ENNReal.ofReal ε := by
            have hε_half_nonneg : 0 ≤ ε / 2 := by
              linarith
            rw [← ENNReal.ofReal_add hε_half_nonneg hε_half_nonneg]
            ring_nf
  rcases h𝒜.mem_supClosure_iff.mp ht'_mem with ⟨P, hP_parts⟩
  exact ⟨FiniteDisjointSemiringApproximation.ofFinpartition P hP_parts hsymmDiff_lt⟩

end MeasureTheory
