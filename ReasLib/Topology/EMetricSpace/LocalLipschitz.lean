/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.EMetricSpace.Variation
import Mathlib.Topology.UnitInterval

/-!
# Local Lipschitz estimates along a curve

A uniform Lipschitz bound in neighborhoods of the trace controls the
variation of the image, without requiring a bound between distant pieces.
-/

public section
open Set
open scoped Topology NNReal ENNReal

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

theorem eVariationOn.comp_le_of_locally_lipschitzOn
    {f : X → Y} {γ : ℝ → X} {a b : ℝ} {C : ℝ≥0}
    (hγ : ContinuousOn γ (Icc a b))
    (hf : ∀ x ∈ γ '' Icc a b, ∃ s ∈ 𝓝 x, LipschitzOnWith C f s) :
    eVariationOn (f ∘ γ) (Icc a b) ≤ C * eVariationOn γ (Icc a b) := by
  by_cases hab : a ≤ b
  · have hloc : ∀ t : Icc a b, ∃ V : Set X,
        IsOpen V ∧ γ t ∈ V ∧ LipschitzOnWith C f V := by
      intro t
      obtain ⟨s, hs, hfs⟩ := hf (γ t) ⟨t, t.property, rfl⟩
      obtain ⟨V, hVs, hVo, htV⟩ := mem_nhds_iff.mp hs
      exact ⟨V, hVo, htV, hfs.mono hVs⟩
    choose V hVo htV hfV using hloc
    let curve : Icc a b → X := fun t => γ t
    have hc : Continuous curve := hγ.domRestrict
    obtain ⟨t, ht0, htm, ⟨n, htn⟩, htV'⟩ :=
      exists_monotone_Icc_subset_open_cover_Icc hab
        (c := fun i => curve ⁻¹' V i)
        (fun i => hc.isOpen_preimage _ (hVo i)) (by
          intro i _
          exact mem_iUnion.mpr ⟨i, htV i⟩)
    let u : ℕ → ℝ := fun i => t i
    have hu : Monotone u := fun i j hij => htm hij
    have hu0 : u 0 = a := ht0
    have hun : u n = b := htn n le_rfl
    have hpiece (i : ℕ) :
        eVariationOn (f ∘ γ) (Icc (u i) (u (i + 1))) ≤
          C * eVariationOn γ (Icc (u i) (u (i + 1))) := by
      obtain ⟨j, hj⟩ := htV' i
      apply (hfV j).comp_eVariationOn_le
      intro z hz
      have hzab : z ∈ Icc a b :=
        ⟨(t i).property.1.trans hz.1, hz.2.trans (t (i + 1)).property.2⟩
      exact hj (show (⟨z, hzab⟩ : Icc a b) ∈ Icc (t i) (t (i + 1)) from hz)
    calc
      eVariationOn (f ∘ γ) (Icc a b) =
          ∑ i ∈ Finset.range n, eVariationOn (f ∘ γ) (Icc (u i) (u (i + 1))) := by
        rw [eVariationOn.sum' (f ∘ γ) hu, hu0, hun]
      _ ≤ ∑ i ∈ Finset.range n, C * eVariationOn γ (Icc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ => hpiece i
      _ = C * eVariationOn γ (Icc a b) := by
        rw [← Finset.mul_sum, eVariationOn.sum' γ hu, hu0, hun]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

theorem BoundedVariationOn.comp_of_locally_lipschitzOn
    {f : X → Y} {γ : ℝ → X} {a b : ℝ} {C : ℝ≥0}
    (hγ : ContinuousOn γ (Icc a b))
    (hf : ∀ x ∈ γ '' Icc a b, ∃ s ∈ 𝓝 x, LipschitzOnWith C f s)
    (hvar : BoundedVariationOn γ (Icc a b)) :
    BoundedVariationOn (f ∘ γ) (Icc a b) :=
  ne_top_of_le_ne_top (by finiteness)
    (eVariationOn.comp_le_of_locally_lipschitzOn hγ hf)

theorem IsCompact.exists_uniform_lipschitzOnWith_nhds
    {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ∀ x ∈ K, ∃ L : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith L f s) :
    ∃ L : ℝ≥0, ∀ x ∈ K, ∃ s ∈ 𝓝 x, LipschitzOnWith L f s := by
  classical
  choose L V hV hLip using hf
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => interior (V x hx))
    (fun x hx => interior_mem_nhds.mpr (hV x hx))
  refine ⟨t.sup (fun x => L x x.property), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨interior (V y y.property), isOpen_interior.mem_nhds hxy, ?_⟩
  intro z hz w hw
  exact (hLip y y.property (interior_subset hz) (interior_subset hw)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Finset.le_sup (f := fun x : K => L x x.property) hy)) zero_le)

theorem LipschitzOnWith.comp_of_locally_lipschitzOn
    {f : X → Y} {γ : ℝ → X} {a b : ℝ} {C L : ℝ≥0}
    (hγ : LipschitzOnWith C γ (Icc a b))
    (hf : ∀ x ∈ γ '' Icc a b, ∃ s ∈ 𝓝 x, LipschitzOnWith L f s) :
    LipschitzOnWith (L * C) (f ∘ γ) (Icc a b) := by
  have hbound (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) : edist (f (γ s)) (f (γ t)) ≤
        ((L * C : ℝ≥0) : ℝ≥0∞) * edist s t := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hvar := eVariationOn.comp_le_of_locally_lipschitzOn
      (hγ.continuousOn.mono hsub)
      (fun x hx => hf x ((image_mono hsub) hx))
    have hγVar := (hγ.mono hsub).eVariationOn_Icc_le
    have hdist : edist s t = ENNReal.ofReal (t - s) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    calc
      edist (f (γ s)) (f (γ t)) ≤ eVariationOn (f ∘ γ) (Icc s t) :=
        eVariationOn.edist_le (f ∘ γ) (s := Icc s t) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
      _ ≤ (L : ℝ≥0∞) * eVariationOn γ (Icc s t) := hvar
      _ ≤ (L : ℝ≥0∞) * ((C : ℝ≥0∞) * ENNReal.ofReal (t - s)) :=
        mul_le_mul_right hγVar _
      _ = ((L * C : ℝ≥0) : ℝ≥0∞) * edist s t := by
        rw [ENNReal.coe_mul, hdist, mul_assoc]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hbound s hs t ht hst
  · simpa only [edist_comm, Function.comp_apply] using hbound t ht s hs hts
