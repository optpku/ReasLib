/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.CenteredTail
public import ReasLib.Analysis.Convex.Volume.BrunnMinkowski
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Grünbaum's inequality at the centroid

Apply the multiplicative Brunn–Minkowski inequality to upper truncations
of the open convex body. The boundary is null, so no boundary regularity
or closedness is needed.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The multiplicative volume bound in a finite-dimensional inner product space. -/
theorem BrunnMinkowski.open_bound_inner {A B C : Set E}
    (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C)
    (hfA : volume A ≠ ⊤) (hfB : volume B ≠ ⊤) (hfC : volume C ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C := by
  let e := stdOrthonormalBasis ℝ E
  let f : (Fin (Module.finrank ℝ E) → ℝ) → E := e.repr.symm ∘ WithLp.toLp 2
  have hf : Continuous f := e.repr.symm.continuous.comp (PiLp.continuous_toLp _ _)
  have hp : MeasurePreserving f volume volume :=
    e.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _)
  have he (S : Set E) (hS : IsOpen S) : volume (f ⁻¹' S) = volume S :=
    hp.measure_preimage hS.measurableSet.nullMeasurableSet
  simp only [measureReal_def, ← he A hA, ← he B hB, ← he C hC]
  apply BrunnMinkowski.open_bound (hA.preimage hf) (hB.preimage hf)
    (by rwa [he _ hA]) (by rwa [he _ hB]) ha hb hab (by rwa [he _ hC])
  intro x hx y hy
  change e.repr.symm (a • WithLp.toLp 2 x + b • WithLp.toLp 2 y) ∈ C
  rw [map_add, map_smul, map_smul]
  exact hm _ hx _ hy

namespace Grunbaum

variable {U : Set E} {L : E →L[ℝ] ℝ}

private theorem exists_pos_mass (ho : IsOpen U) (hfin : volume U ≠ ⊤)
    (hpos : volume U ≠ 0) (hL : L ≠ 0) (hi : Integrable L (volume.restrict U))
    (hmean : ∫ x in U, L x = 0) :
    ∃ t > (0 : ℝ), 0 < (volume.restrict U).real {x | t < L x} := by
  have hex : ∃ x ∈ U, 0 < L x := by
    by_contra! hn
    have hneg : 0 ≤ᵐ[volume.restrict U] (fun x => -L x) := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact neg_nonneg.mpr (hn x hx)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hneg hi.neg).mp (by
      change ∫ x in U, -L x = 0
      rw [integral_neg, hmean, neg_zero])
    have hker : volume {x | L x = 0} = 0 := by
      apply Measure.addHaar_submodule volume (LinearMap.ker L.toLinearMap)
      intro h
      exact hL (ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x)
    have hne : ∀ᵐ x ∂volume.restrict U, L x ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simpa using hker))
    haveI : NeBot (ae (volume.restrict U)) := ae_neBot.mpr (by
      intro h
      exact hpos (by rw [← Measure.restrict_apply_univ, h]; rfl))
    obtain ⟨x, hx, hn⟩ := (hzero.and hne).exists
    exact hn (neg_eq_zero.mp hx)
  obtain ⟨x, hx, h⟩ := hex
  obtain ⟨t, ht, ht'⟩ := exists_between h
  have ho' : IsOpen {y | t < L y} := isOpen_lt continuous_const L.continuous
  refine ⟨t, ht, ?_⟩
  rw [measureReal_restrict_apply ho'.measurableSet, measureReal_def]
  exact ENNReal.toReal_pos ((ho'.inter ho).measure_pos volume ⟨x, ht', hx⟩).ne'
    (measure_ne_top_of_subset inter_subset_right hfin)

private theorem open_body (ho : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hpos : volume U ≠ 0) (hL : L ≠ 0)
    (hi : Integrable L (volume.restrict U)) (hmean : ∫ x in U, L x = 0) :
    volume.real U * Real.exp (-1) ≤ (volume.restrict U).real {x | 0 < L x} := by
  have hf : volume U ≠ ⊤ := hb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hf
  have hu : (volume.restrict U).real univ = volume.real U := by
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  rw [← hu]
  refine centered_tail hi hmean ?_ (exists_pos_mass ho hf hpos hL hi hmean) ?_
  · obtain ⟨C, hC⟩ := hb.exists_norm_le
    let t := -(‖L‖ * |C| + 1)
    refine ⟨t, neg_neg_of_pos (by positivity), measureReal_congr ?_⟩
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hn := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      ((hC x hx).trans (le_abs_self _)) (norm_nonneg L))
    rw [Real.norm_eq_abs] at hn
    refine propext (iff_of_true ?_ (mem_univ x))
    change t < L x
    unfold t
    linarith [(abs_le.mp hn).1]
  · let T := fun t : ℝ => {x | t < L x} ∩ U
    have hot (t : ℝ) : IsOpen (T t) := (isOpen_lt continuous_const L.continuous).inter ho
    have hft (t : ℝ) : volume (T t) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hf
    have he (t : ℝ) : (volume.restrict U).real {x | t < L x} = volume.real (T t) :=
      measureReal_restrict_apply (isOpen_lt continuous_const L.continuous).measurableSet
    intro s t a b ha hd hab hz
    rw [he, he, he]
    apply BrunnMinkowski.open_bound_inner (hot _) (hot _) (hot _) (hft _) (hft _) (hft _) ha hd hab
    intro x hx y hy
    refine ⟨?_, hc hx.2 hy.2 ha.le hd.le hab⟩
    change 0 < L (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hz]
    exact add_lt_add (mul_lt_mul_of_pos_left hx.1 ha) (mul_lt_mul_of_pos_left hy.1 hd)

/-- A nontrivial positive open halfspace through the centroid retains at least
an `exp (-1)` fraction of the volume. -/
theorem volume_lower (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hpos : volume U ≠ 0) (hL : L ≠ 0) (hmean : L (⨍ x in U, x) = 0) :
    volume.real U * Real.exp (-1) ≤ (volume.restrict U).real {x | 0 < L x} := by
  have hf : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hi : Integrable (fun x => x) (volume.restrict U) :=
    (continuousOn_id.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hm : ∫ x in U, L x = 0 := by
    rw [L.integral_comp_comm (φ := fun x => x) hi,
      ← measure_smul_setAverage (μ := volume) (f := fun x : E => x) (s := U) hf, map_smul,
      hmean, smul_zero]
  have he := interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)
  rw [← measureReal_congr he, ← Measure.restrict_congr_set he]
  apply open_body isOpen_interior hc.interior (hb.subset interior_subset)
    (by rwa [measure_congr he]) hL
  · rw [Measure.restrict_congr_set he]
    exact L.integrable_comp hi
  · rwa [Measure.restrict_congr_set he]

end Grunbaum
