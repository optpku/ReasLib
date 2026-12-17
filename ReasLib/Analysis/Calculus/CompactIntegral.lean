/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth integrals over a fixed compact set

Joint smoothness in a neighborhood of each point of a product suffices.
Compactness produces the uniform majorants needed for differentiation.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace MeasureTheory

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set E} {U : Set X} {x : X}

omit [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [NormedSpace ℝ F] in
private theorem uniform_on_compact {g : X × E → F}
    (hK : IsCompact K) (hx : U ∈ 𝓝 x)
    (h : ∀ z ∈ U, ∀ y ∈ K, ContinuousAt g (z,y)) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
      ∃ C : ℝ, ∀ y ∈ K, ∀ z ∈ closedBall x r, ‖g (z,y)‖ ≤ C := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hx
  have hc : ContinuousOn g (closedBall x r ×ˢ K) :=
    fun p hp => (h _ (hs hp.1) _ hp.2).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod hK).exists_bound_of_continuousOn hc
  exact ⟨r,hr,hs,C,fun _ hy _ hz => hC _ ⟨hz,hy⟩⟩

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedSpace ℝ F] in
private theorem compact_slice {g : X × E → F} {z : X}
    (h : ∀ y ∈ K, ContinuousAt g (z,y)) : ContinuousOn (fun y => g (z,y)) K :=
  fun y hy => ((h y hy).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- One differentiation of a parametrized integral, preserving joint regularity of
the integrand of its derivative. -/
theorem exists_fderiv_integral_compact {f : X × E → F} {n : ℕ}
    (hK : IsCompact K) (hu : IsOpen U)
    (hf : ∀ z ∈ U, ∀ y ∈ K, ContDiffAt ℝ (↑n + 1) f (z,y)) :
    ∃ g : X × E → X →L[ℝ] F, (∀ z ∈ U, ∀ y ∈ K, ContDiffAt ℝ n g (z,y)) ∧
      ∀ z ∈ U, HasFDerivAt (fun x => ∫ y in K, f (x,y) ∂μ) (∫ y in K, g (z,y) ∂μ) z := by
  let g := fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ X E)
  have hg : ∀ z ∈ U, ∀ y ∈ K, ContDiffAt ℝ n g (z,y) := by
    intro z hz y hy
    exact ((hf z hz y hy).fderiv_right (m := n) le_rfl).clm_comp contDiffAt_const
  refine ⟨g, hg, ?_⟩
  intro z hz
  obtain ⟨r,hr,hs,C,hC⟩ := uniform_on_compact hK (hu.mem_nhds hz)
    (fun w hw y hy => (hg w hw y hy).continuousAt)
  have hi (w) (hw : w ∈ U) : IntegrableOn (fun y => f (w,y)) K μ :=
    (compact_slice (fun y hy => (hf w hw y hy).continuousAt)).integrableOn_compact hK
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w y => f (w,y))
    (F' := fun w y => g (w,y)) (bound := fun _ => C) (closedBall_mem_nhds _ hr)
    ((eventually_mem_set.mpr (hu.mem_nhds hz)).mono
      (fun w hw => (hi w hw).aestronglyMeasurable)) (hi z hz)
    ((compact_slice (fun y hy => (hg z hz y hy).continuousAt)).integrableOn_compact hK).aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono hC)
    (integrableOn_const hK.measure_lt_top.ne) ?_
  refine (ae_restrict_mem hK.measurableSet).mono fun y hy w hw => ?_
  exact ((hf w (hs hw) y hy).differentiableAt (by simp)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).prodMk (hasFDerivAt_const y w))

/-- C³ dependence of a compact integral on a finite-dimensional parameter.
The extra derivative allows the continuity step to use the same lemma. -/
theorem contDiffAt_three_integral_compact {f : X × E → F}
    (hK : IsCompact K) (hu : IsOpen U)
    (hf : ∀ z ∈ U, ∀ y ∈ K, ContDiffAt ℝ 4 f (z,y)) (hx : x ∈ U) :
    ContDiffAt ℝ 3 (fun z => ∫ y in K, f (z,y) ∂μ) x := by
  obtain ⟨g,hg,dg⟩ := exists_fderiv_integral_compact (μ := μ) (n := 3) hK hu hf
  obtain ⟨j,hj,dj⟩ := exists_fderiv_integral_compact (μ := μ) (n := 2) hK hu hg
  obtain ⟨k,hk,dk⟩ := exists_fderiv_integral_compact (μ := μ) (n := 1) hK hu hj
  obtain ⟨_,_,dl⟩ := exists_fderiv_integral_compact (μ := μ) (n := 0) hK hu hk
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr ⟨_, ⟨U, hu.mem_nhds hx, dg⟩, ?_⟩
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨_, ⟨U, hu.mem_nhds hx, dj⟩, ?_⟩
  exact contDiffAt_one_iff.mpr ⟨_, U, hu.mem_nhds hx,
    fun z hz => (dl z hz).continuousAt.continuousWithinAt, dk⟩

/-- A scalar derivative under the integral on a compact set. -/
theorem hasDerivAt_integral_compact {V : Set ℝ} {t : ℝ} {f g : ℝ × E → F}
    (hK : IsCompact K) (ht : V ∈ 𝓝 t)
    (hf : ∀ z ∈ V, ∀ y ∈ K, ContinuousAt f (z,y))
    (hg : ∀ z ∈ V, ∀ y ∈ K, ContinuousAt g (z,y))
    (hd : ∀ z ∈ V, ∀ y ∈ K, HasDerivAt (fun s => f (s,y)) (g (z,y)) z) :
    HasDerivAt (fun s => ∫ y in K, f (s,y) ∂μ) (∫ y in K, g (t,y) ∂μ) t := by
  obtain ⟨r,hr,hs,C,hC⟩ := uniform_on_compact hK ht hg
  have hi (w) (hw : w ∈ V) : IntegrableOn (fun y => f (w,y)) K μ :=
    (compact_slice (hf w hw)).integrableOn_compact hK
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w y => f (w,y))
    (F' := fun w y => g (w,y)) (bound := fun _ => C) (closedBall_mem_nhds _ hr)
    ((eventually_mem_set.mpr ht).mono (fun w hw => (hi w hw).aestronglyMeasurable))
    (hi t (mem_of_mem_nhds ht))
    ((compact_slice (hg t (mem_of_mem_nhds ht))).integrableOn_compact hK).aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono hC) (integrableOn_const hK.measure_lt_top.ne)
    ((ae_restrict_mem hK.measurableSet).mono (fun _ hy w hw => hd w (hs hw) _ hy))).2

end MeasureTheory
