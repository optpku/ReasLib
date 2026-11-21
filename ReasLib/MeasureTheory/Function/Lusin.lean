module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.MeasureTheory.Measure.CountableUnion
import ReasLib.Topology.Continuity
import ReasLib.Topology.LocallyFinite.Intervals

public section

open MeasureTheory

/-- On a closed real unit interval with integer endpoints, a Borel measurable real-valued
map is continuous on a closed subset whose omission from the interval has Lebesgue measure
less than any prescribed positive tolerance. -/
lemma Measurable.exists_isClosed_continuousOn_volume_Icc_diff_lt {f : ℝ → ℝ} (hf : Measurable f)
    (a : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Set ℝ,
      C ⊆ Set.Icc (a : ℝ) (a + 1) ∧
        IsClosed C ∧
        ContinuousOn f C ∧
        volume (Set.Icc (a : ℝ) (a + 1) \ C) < ENNReal.ofReal δ := by
  classical
  let I : Set ℝ := Set.Icc (a : ℝ) (a + 1)
  let ι : Type := {ab : ℚ × ℚ // ab.1 < ab.2}
  let B : ι → Set ℝ := fun i ↦ Set.Ioo (i.1.1 : ℝ) (i.1.2 : ℝ)
  let step : ι → ℝ := fun i ↦ δ / 16 / 2 ^ Encodable.encode i
  have hstep_pos : ∀ i : ι, 0 < step i := by
    intro i
    dsimp [step]
    positivity
  have hstep_nonneg : ∀ i : ι, 0 ≤ step i := by
    intro i
    exact le_of_lt (hstep_pos i)
  have hA_measurable : ∀ i : ι, MeasurableSet (I ∩ f ⁻¹' B i) := by
    intro i
    refine measurableSet_Icc.inter ?_
    exact hf (isOpen_Ioo.measurableSet)
  have hA_ne_top : ∀ i : ι, volume (I ∩ f ⁻¹' B i) ≠ ⊤ := by
    intro i
    have hfinite : volume (I ∩ f ⁻¹' B i) < ⊤ := by
      have hI : volume I < ⊤ := by
        dsimp [I]
        rw [Real.volume_Icc, add_sub_cancel_left]
        exact ENNReal.ofReal_lt_top
      exact (measure_mono (Set.inter_subset_left : I ∩ f ⁻¹' B i ⊆ I)).trans_lt hI
    exact hfinite.ne
  have hClosedApprox : ∀ i : ι, ∃ F : Set ℝ,
      F ⊆ I ∩ f ⁻¹' B i ∧ IsClosed F ∧ volume ((I ∩ f ⁻¹' B i) \ F) < ENNReal.ofReal (step i) := by
    intro i
    have hstep_ne : ENNReal.ofReal (step i) ≠ 0 := by
      have : 0 < ENNReal.ofReal (step i) := by positivity
      exact this.ne'
    exact (hA_measurable i).exists_isClosed_sdiff_lt (hA_ne_top i) hstep_ne
  choose F hFsub hFclosed hFmeasure using hClosedApprox
  have hOpenApprox : ∀ i : ι, ∃ U : Set ℝ,
      I ∩ f ⁻¹' B i ⊆ U ∧ IsOpen U ∧ volume (U \ (I ∩ f ⁻¹' B i)) < ENNReal.ofReal (step i) := by
    intro i
    have hstep_ne : ENNReal.ofReal (step i) ≠ 0 := by
      have : 0 < ENNReal.ofReal (step i) := by positivity
      exact this.ne'
    rcases (hA_measurable i).exists_isOpen_sdiff_lt (hA_ne_top i) hstep_ne with
      ⟨U, hUsub, hUopen, _hUfinite, hUmeasure⟩
    exact ⟨U, hUsub, hUopen, hUmeasure⟩
  choose U hUsub hUopen hUmeasure using hOpenApprox
  let bad : ι → Set ℝ := fun i ↦ U i \ F i
  let C : Set ℝ := I \ ⋃ i, bad i
  have hCsub : C ⊆ I := by
    intro x hx
    exact hx.1
  have hCclosed : IsClosed C := by
    -- The bad sets are open, so removing their union from the closed interval keeps a closed set.
    have hBadOpen : ∀ i : ι, IsOpen (bad i) := by
      intro i
      simpa [bad, Set.sdiff_eq, Set.inter_comm] using (hUopen i).inter (hFclosed i).isOpen_compl
    have hUnionOpen : IsOpen (⋃ i, bad i) := isOpen_iUnion hBadOpen
    dsimp [C, I]
    simpa [Set.sdiff_eq, Set.inter_assoc] using (isClosed_Icc.inter hUnionOpen.isClosed_compl)
  have hPreimageEq :
      ∀ i : ι, C ∩ f ⁻¹' B i = C ∩ U i := by
    intro i
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      exact hUsub i ⟨hCsub hx.1, hx.2⟩
    · intro hx
      refine ⟨hx.1, ?_⟩
      have hxC : x ∈ C := hx.1
      have hxNotBad : x ∉ bad i := by
        intro hbad
        exact hxC.2 (Set.mem_iUnion.2 ⟨i, hbad⟩)
      have hxF : x ∈ F i := by
        by_contra hxF
        exact hxNotBad ⟨hx.2, hxF⟩
      exact (hFsub i hxF).2
  have hCcont : ContinuousOn f C := by
    -- The rational intervals form a basis, and on `C` their preimages are relatively open.
    refine Real.continuousOn_of_preimage_eq_open_inter_rat ?_
    intro q r hqr
    let i : ι := ⟨(q, r), hqr⟩
    refine ⟨U i, hUopen i, ?_⟩
    simpa [B, i] using hPreimageEq i
  have hbad_measure :
      ∀ i : ι, volume (bad i) < ENNReal.ofReal (δ / 8 / 2 ^ Encodable.encode i) := by
    intro i
    have hsubset :
        bad i ⊆ (U i \ (I ∩ f ⁻¹' B i)) ∪ ((I ∩ f ⁻¹' B i) \ F i) := by
      intro x hx
      by_cases hxA : x ∈ I ∩ f ⁻¹' B i
      · exact Or.inr ⟨hxA, hx.2⟩
      · exact Or.inl ⟨hx.1, hxA⟩
    calc
      volume (bad i) ≤ volume ((U i \ (I ∩ f ⁻¹' B i)) ∪ ((I ∩ f ⁻¹' B i) \ F i)) := by
        exact measure_mono hsubset
      _ ≤ volume (U i \ (I ∩ f ⁻¹' B i)) + volume ((I ∩ f ⁻¹' B i) \ F i) := measure_union_le _ _
      _ < ENNReal.ofReal (step i) + ENNReal.ofReal (step i) := by
        exact ENNReal.add_lt_add (hUmeasure i) (hFmeasure i)
      _ = ENNReal.ofReal (δ / 8 / 2 ^ Encodable.encode i) := by
        rw [← ENNReal.ofReal_add (hstep_nonneg i) (hstep_nonneg i)]
        dsimp [step]
        ring_nf
  have hdiff_subset : I \ C ⊆ ⋃ i, bad i := by
    intro x hx
    have hxC : x ∉ C := hx.2
    by_contra hxBad
    exact hxC ⟨hx.1, hxBad⟩
  have hbadUnion : volume (⋃ i : ι, bad i) ≤ ENNReal.ofReal (δ / 4) := by
    simpa [show 2 * (δ / 8) = δ / 4 by ring_nf] using
      MeasureTheory.Measure.iUnion_le_of_geometric_bound volume (s := bad) (c := δ / 8) (by positivity)
        hbad_measure
  refine ⟨C, hCsub, hCclosed, hCcont, ?_⟩
  calc
    volume (I \ C) ≤ volume (⋃ i, bad i) := measure_mono hdiff_subset
    _ ≤ ENNReal.ofReal (δ / 4) := hbadUnion
    _ < ENNReal.ofReal δ := by
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)

/-- Lusin’s theorem for Lebesgue measure on ℝ: a Borel measurable real-valued map is
continuous on a closed set whose complement has Lebesgue measure less than any prescribed
positive tolerance. -/
theorem Measurable.exists_isClosed_continuousOn_volume_compl_lt {f : ℝ → ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set ℝ, IsClosed C ∧ ContinuousOn f C ∧ volume Cᶜ < ENNReal.ofReal ε := by
  classical
  let I : ℤ → Set ℝ := fun z ↦ Set.Icc (z : ℝ) (z + 1)
  have hlocal :
      ∀ z : ℤ, ∃ C : Set ℝ,
        C ⊆ I z ∧ IsClosed C ∧ ContinuousOn f C ∧
          volume (I z \ C) < ENNReal.ofReal (ε / 4 / 2 ^ Encodable.encode z) := by
    intro z
    have hbudget : 0 < ε / 4 / 2 ^ Encodable.encode z := by
      positivity
    simpa [I] using hf.exists_isClosed_continuousOn_volume_Icc_diff_lt z hbudget
  choose C hCsub hCclosed hCcont hCmeasure using hlocal
  let K : Set ℝ := ⋃ z : ℤ, C z
  have hlocIntervals : LocallyFinite I := by
    simpa [I] using Real.locallyFinite_Icc_intCast_add_one
  have hlocC : LocallyFinite C := hlocIntervals.subset hCsub
  have hKclosed : IsClosed K := by
    simpa [K] using hlocC.isClosed_iUnion hCclosed
  have hKcont : ContinuousOn f K := by
    simpa [K] using hlocC.continuousOn_iUnion hCclosed hCcont
  have hcover : (⋃ z : ℤ, I z) = Set.univ := by
    simpa [I] using (iUnion_Icc_intCast ℝ)
  have hcompl_subset : Kᶜ ⊆ ⋃ z : ℤ, I z \ C z := by
    intro x hx
    have hxCover : x ∈ ⋃ z : ℤ, I z := by
      rw [hcover]
      trivial
    rcases Set.mem_iUnion.1 hxCover with ⟨z, hz⟩
    refine Set.mem_iUnion.2 ⟨z, ?_⟩
    refine ⟨hz, ?_⟩
    intro hxC
    exact hx (Set.mem_iUnion.2 ⟨z, hxC⟩)
  have hglobalUnion :
      volume (⋃ z : ℤ, I z \ C z) ≤ ENNReal.ofReal (ε / 2) := by
    simpa [show 2 * (ε / 4) = ε / 2 by ring_nf] using
      MeasureTheory.Measure.iUnion_le_of_geometric_bound volume (s := fun z ↦ I z \ C z) (c := ε / 4)
        (by positivity) hCmeasure
  refine ⟨K, hKclosed, hKcont, ?_⟩
  calc
    volume Kᶜ ≤ volume (⋃ z : ℤ, I z \ C z) := measure_mono hcompl_subset
    _ ≤ ENNReal.ofReal (ε / 2) := hglobalUnion
    _ < ENNReal.ofReal ε := by
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
