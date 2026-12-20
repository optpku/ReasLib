/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounds for monotone weights

The second mean value theorem controls a weighted integral through the
increments of a primitive. When the absolute value of a continuous weight
is decreasing, the weight cannot change sign unless it stays zero from
that point onwards.
-/

public section

open MeasureTheory Set

variable {a b : ℝ} {g : ℝ → ℝ}

/-- Once the weight vanishes it is identically zero to the right. -/
theorem ContinuousOn.sign_of_antitoneOn_abs (hc : ContinuousOn g (Icc a b))
    (hg : AntitoneOn (fun t ↦ |g t|) (Icc a b)) :
    (∀ t ∈ Icc a b, 0 ≤ g t) ∨ (∀ t ∈ Icc a b, g t ≤ 0) := by
  have aux (t : ℝ) (ht : t ∈ Icc a b) (hz : 0 ∈ uIcc (g a) (g t)) : g t = 0 := by
    obtain ⟨u, hu, hu₀⟩ :=
      intermediate_value_uIcc (hc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)) hz
    rw [uIcc_of_le ht.1] at hu
    have h := hg (Icc_subset_Icc_right ht.2 hu) ht hu.2
    dsimp only at h
    rwa [hu₀, abs_zero, abs_nonpos_iff] at h
  rcases le_total 0 (g a) with h | h
  · left
    intro t ht
    by_contra! hneg
    exact hneg.ne (aux t ht (by rw [uIcc_comm, uIcc_of_le (hneg.le.trans h)]; exact ⟨hneg.le, h⟩))
  · right
    intro t ht
    by_contra! hpos
    exact hpos.ne' (aux t ht (by rw [uIcc_of_le (h.trans hpos.le)]; exact ⟨h, hpos.le⟩))

/-- Exact variation for an amplitude decreasing in absolute value. -/
theorem ContinuousOn.eVariationOn_of_antitoneOn_abs (hc : ContinuousOn g (Icc a b))
    (hg : AntitoneOn (fun t ↦ |g t|) (Icc a b)) (hab : a ≤ b) :
    eVariationOn g (Icc a b) = ENNReal.ofReal (|g a| - |g b|) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rcases hc.sign_of_antitoneOn_abs hg with h | h
  · have hm : MonotoneOn (-g) (Icc a b) := by
      intro x hx y hy hxy
      simpa only [Pi.neg_apply, neg_le_neg_iff, abs_of_nonneg (h x hx),
        abs_of_nonneg (h y hy)] using hg hx hy hxy
    have he := hm.eVariationOn_eq ha hb
    rw [inter_self] at he
    simpa only [eVariationOn, Pi.neg_apply, edist_neg_neg, neg_sub_neg,
      abs_of_nonneg (h a ha), abs_of_nonneg (h b hb)] using he
  · have hm : MonotoneOn g (Icc a b) := by
      intro x hx y hy hxy
      simpa only [abs_of_nonpos (h x hx), abs_of_nonpos (h y hy), neg_le_neg_iff] using hg hx hy hxy
    simpa only [inter_self, abs_of_nonpos (h a ha), abs_of_nonpos (h b hb), neg_sub_neg]
      using hm.eVariationOn_eq ha hb

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- The vector-valued second mean value bound for a signed amplitude. -/
theorem exists_norm_integral_smul_le_of_antitoneOn_abs (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (hg : AntitoneOn (fun t ↦ |g t|) (Icc a b))
    (hf : IntervalIntegrable f volume a b) :
    ∃ ξ ∈ Icc a b, ‖∫ t in a..b, g t • f t‖ ≤ |g a| * ‖∫ t in a..ξ, f t‖ := by
  obtain ⟨ξ, hξ, h⟩ :=
    exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn (f := fun t ↦ |g t|) hab (abs_nonneg _) hg hf
  refine ⟨ξ, hξ, le_trans (le_of_eq ?_) h⟩
  rcases hc.sign_of_antitoneOn_abs hg with hpos | hneg
  · apply congrArg Norm.norm
    exact integral_congr fun x hx ↦ by rw [abs_of_nonneg (hpos x (by rwa [uIcc_of_le hab] at hx))]
  · rw [← norm_neg (∫ t in a..b, g t • f t), ← integral_neg]
    apply congrArg Norm.norm
    exact integral_congr fun x hx ↦ by
      rw [abs_of_nonpos (hneg x (by rwa [uIcc_of_le hab] at hx)), neg_smul]

end intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}

/-- Using the derivative within the interval avoids any endpoint regularity
assumption on the extension of the function. -/
theorem ContDiffOn.intervalIntegrable_deriv_Icc (hF : ContDiffOn ℝ 1 F (Icc a b)) (hab : a < b) :
    IntervalIntegrable (deriv F) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have h : IntegrableOn (derivWithin F (Icc a b)) (Icc a b) := (hF.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).integrableOn_Icc
  refine (h.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

namespace intervalIntegral

variable [CompleteSpace E]

theorem integral_deriv_eq_sub_of_mem_Icc (hF : ContDiffOn ℝ 1 F (Icc a b)) (hab : a < b)
    {ξ : ℝ} (hξ : ξ ∈ Icc a b) : ∫ t in a..ξ, deriv F t = F ξ - F a :=
  integral_eq_sub_of_hasDerivAt_of_le hξ.1
    (hF.continuousOn.mono (Icc_subset_Icc_right hξ.2))
    (fun _ ht ↦ hF.differentiableOn_one.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hξ.2)))
    ((hF.intervalIntegrable_deriv_Icc hab).mono_set
      (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab.le])))

/-- A signed decreasing amplitude costs at most the oscillation of its
primitive relative to the left endpoint. -/
theorem norm_integral_smul_le_of_hasDerivAt {f : ℝ → E} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (hg : AntitoneOn (fun t ↦ |g t|) (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume a b) {D : ℝ} (hD : ∀ x ∈ Icc a b, ‖F x - F a‖ ≤ D) :
    ‖∫ t in a..b, g t • f t‖ ≤ |g a| * D := by
  obtain ⟨ξ, hξ, h⟩ := exists_norm_integral_smul_le_of_antitoneOn_abs hab hc hg hf
  rw [integral_eq_sub_of_hasDerivAt_of_le hξ.1 (hF.mono (Icc_subset_Icc_right hξ.2))
    (fun x ht ↦ hd x ⟨ht.1, ht.2.trans_le hξ.2⟩)
    (hf.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab])))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hD ξ hξ) (abs_nonneg _))

theorem norm_integral_smul_deriv_le_of_antitoneOn_abs (hab : a < b)
    (hc : ContinuousOn g (Icc a b)) (hg : AntitoneOn (fun t ↦ |g t|) (Icc a b))
    (hF : ContDiffOn ℝ 1 F (Icc a b)) {D : ℝ} (hD : ∀ x ∈ Icc a b, ‖F x - F a‖ ≤ D) :
    ‖∫ t in a..b, g t • deriv F t‖ ≤ |g a| * D :=
  norm_integral_smul_le_of_hasDerivAt hab.le hc hg hF.continuousOn
    (fun _ ht ↦ hF.differentiableOn_one.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hF.intervalIntegrable_deriv_Icc hab) hD

/-- The integration-by-parts remainder for any continuous monotone
weight. The primitive can take values in any real Banach space. -/
theorem exists_norm_integral_smul_deriv_sub_le (hab : a < b)
    (hc : ContinuousOn g (Icc a b)) (hg : MonotoneOn g (Icc a b))
    (hF : ContDiffOn ℝ 1 F (Icc a b)) :
    ∃ ξ ∈ Icc a b, ‖(∫ t in a..b, g t • deriv F t) - (g b • F b - g a • F a)‖ ≤
      (g b - g a) * ‖F ξ‖ := by
  obtain ⟨L, hL, hval⟩ := exists_dual_vector'' ℝ
    ((∫ t in a..b, g t • deriv F t) - (g b • F b - g a • F a))
  have hi := hF.intervalIntegrable_deriv_Icc hab
  have hL' : IntervalIntegrable (fun t ↦ L (deriv F t)) volume a b :=
    intervalIntegrable_iff.mpr (L.integrable_comp hi.def')
  have hgc : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hab.le]
  have hsub : AntitoneOn (fun t ↦ g b - g t) (Icc a b) :=
    fun _ hx _ hy hxy ↦ sub_le_sub_left (hg hx hy hxy) _
  obtain ⟨ξ, hξ, h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hab.le (f := fun t ↦ g b - g t) (by simp) hsub hL'
  refine ⟨ξ, hξ, ?_⟩
  simp only [sub_mul] at h
  rw [integral_sub (hL'.const_mul _) (hL'.continuousOn_mul hgc), integral_const_mul,
    L.intervalIntegral_comp_comm hi, integral_deriv_eq_sub_of_mem_Icc hF hab (right_mem_Icc.mpr hab.le),
    L.intervalIntegral_comp_comm (hi.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab.le]))),
    integral_deriv_eq_sub_of_mem_Icc hF hab hξ, map_sub, map_sub] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hval
  rw [← hval, map_sub, map_sub, map_smul, map_smul, ← L.intervalIntegral_comp_comm
    (hi.continuousOn_smul hgc)]
  simp only [map_smul, smul_eq_mul]
  have hle := (L.le_opNorm (F ξ)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  rw [Real.norm_eq_abs] at hle
  refine le_trans (b := (g b - g a) * (-L (F ξ))) (le_of_eq ?_) ?_
  · linarith
  · exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hle)
      (sub_nonneg.mpr (hg (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le))

/-- The endpoint error in integration by parts is bounded by the variation
of the differentiable weight times any uniform bound for the primitive. -/
theorem norm_integral_smul_deriv_sub_le (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hF : ContDiffOn ℝ 1 F (Icc a b)) {M : ℝ} (hM : ∀ t ∈ Icc a b, ‖F t‖ ≤ M) :
    ‖(∫ t in a..b, g t • deriv F t) - (g b • F b - g a • F a)‖ ≤ M * ∫ t in a..b, |deriv g t| := by
  have hi := hg.intervalIntegrable_deriv_Icc hab
  have hc : ContinuousOn F (uIcc a b) := by rw [uIcc_of_le hab.le]; exact hF.continuousOn
  have hip := integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (show ContinuousOn g (uIcc a b) from (uIcc_of_le hab.le).symm ▸ hg.continuousOn) hc
    (by rw [min_eq_left hab.le, max_eq_right hab.le]
        exact fun _ ht ↦ hg.differentiableOn_one.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (by rw [min_eq_left hab.le, max_eq_right hab.le]
        exact fun _ ht ↦ hF.differentiableOn_one.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hi (hF.intervalIntegrable_deriv_Icc hab)
  rw [hip, sub_right_comm, sub_self, zero_sub, norm_neg, ← integral_const_mul]
  refine (norm_integral_le_integral_norm hab.le).trans
    (integral_mono_on hab.le (hi.smul_continuousOn hc).norm (hi.abs.const_mul M) ?_)
  intro t ht
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t ht) (abs_nonneg _)

end intervalIntegral
