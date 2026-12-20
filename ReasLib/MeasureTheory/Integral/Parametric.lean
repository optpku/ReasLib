/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.IsLUB

/-!
# Differentiation under the integral sign

For a real-valued integrand with integrable slices on an open real
parameter set, the derivative can be passed through the integral
if the parameter derivatives exist throughout the set almost
everywhere and one integrable function bounds their norms.
Difference quotients give almost-everywhere strong measurability
of the derivative slices, and the common bound gives integrability.
-/

open Filter
open scoped Topology

universe u

namespace MeasureTheory

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}

/-- If the slices on an open interval are integrable and the parameter derivative exists
throughout the interval almost everywhere, the derivative slice at each interior point is
almost everywhere strongly measurable. -/
private lemma deriv_slice_aestronglyMeasurable_on_Ioo
    {a b x : ℝ} (hx : x ∈ Set.Ioo a b) {f f' : α → ℝ → ℝ}
    (h_int : ∀ y ∈ Set.Ioo a b, Integrable (fun ω ↦ f ω y) μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ Set.Ioo a b, HasDerivAt (f ω) (f' ω y) y) :
    AEStronglyMeasurable (fun ω ↦ f' ω x) μ := by
  -- Choose a sequence approaching `x` from the right while staying in the interval.
  obtain ⟨y, _, hy_mem, hy_tendsto⟩ :=
    exists_seq_strictAnti_tendsto' (show x < b from hx.2)
  have hy_mem' : ∀ n, y n ∈ Set.Ioo a b := fun n ↦
    ⟨hx.1.trans (hy_mem n).1, (hy_mem n).2⟩
  have hy_tendsto_ne : Tendsto y atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ?_
    exact ⟨hy_tendsto, Eventually.of_forall (fun n ↦ (hy_mem n).1.ne')⟩
  have hslope_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ slope (f ω) x (y n)) μ := by
    intro n
    -- Each slope is a scalar multiple of the difference of two integrable slices.
    simpa [slope_def_module, smul_eq_mul] using
      (((h_int (y n) (hy_mem' n)).sub (h_int x hx)).aestronglyMeasurable).const_mul
        ((y n - x)⁻¹)
  have hslope_tendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ slope (f ω) x (y n)) atTop (𝓝 (f' ω x)) := by
    -- For almost every `ω`, the slopes converge to the derivative at `x`.
    filter_upwards [h_diff] with ω hω
    exact (hω x hx).tendsto_slope.comp hy_tendsto_ne
  exact aestronglyMeasurable_of_tendsto_ae atTop hslope_meas hslope_tendsto

/-- On an open parameter set with integrable slices and almost-everywhere differentiability
throughout the set, the derivative slice at each point of the set is almost everywhere strongly
measurable. -/
private lemma deriv_slice_aestronglyMeasurable
    {I : Set ℝ} (hI_open : IsOpen I) {x : ℝ} (hx : x ∈ I) {f f' : α → ℝ → ℝ}
    (h_int : ∀ y ∈ I, Integrable (fun ω ↦ f ω y) μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ I, HasDerivAt (f ω) (f' ω y) y) :
    AEStronglyMeasurable (fun ω ↦ f' ω x) μ := by
  obtain ⟨a, b, hx', hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI_open.mem_nhds hx)
  have h_int_Ioo : ∀ y ∈ Set.Ioo a b, Integrable (fun ω ↦ f ω y) μ := fun y hy ↦
    h_int y (hIoo hy)
  have h_diff_Ioo : ∀ᵐ ω ∂μ, ∀ y ∈ Set.Ioo a b, HasDerivAt (f ω) (f' ω y) y := by
    filter_upwards [h_diff] with ω hω
    intro y hy
    exact hω y (hIoo hy)
  exact deriv_slice_aestronglyMeasurable_on_Ioo hx' h_int_Ioo h_diff_Ioo

/-- If the slices of a real-valued integrand are integrable on an open parameter set and,
almost everywhere in the integration variable, the parameter derivative exists throughout
that set and its norm is uniformly bounded by one integrable function, then each derivative
slice is integrable and its integral is the derivative of the parametric integral. -/
public theorem hasDerivAt_integral_of_dominated_on_open
    {I : Set ℝ} (hI_open : IsOpen I) {x : ℝ} (hx : x ∈ I) {f f' : α → ℝ → ℝ}
    {bound : α → ℝ} (h_int : ∀ y ∈ I, Integrable (fun ω ↦ f ω y) μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ I, HasDerivAt (f ω) (f' ω y) y)
    (h_bound : ∀ᵐ ω ∂μ, ∀ y ∈ I, ‖f' ω y‖ ≤ bound ω)
    (h_bound_int : Integrable bound μ) :
    Integrable (fun ω ↦ f' ω x) μ ∧
      HasDerivAt (fun y ↦ ∫ ω, f ω y ∂μ) (∫ ω, f' ω x ∂μ) x := by
  have h_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω ↦ f ω y) μ := by
    -- Integrable slices are automatically almost everywhere strongly measurable.
    filter_upwards [hI_open.mem_nhds hx] with y hy
    exact (h_int y hy).aestronglyMeasurable
  exact
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y ω ↦ f ω y)
      (F' := fun y ω ↦ f' ω y) (hI_open.mem_nhds hx) h_meas (h_int x hx)
      (deriv_slice_aestronglyMeasurable hI_open hx h_int h_diff) h_bound h_bound_int h_diff

/-- Differentiate a parameter-dependent integral whose derivative is a finite sum of integrable terms. -/
public theorem hasDerivAt_integral_sum_of_dominated {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {μ : Measure X}
    (F : ℝ → X → E) (D : ι → ℝ → X → E) (s : ℝ) {bound : X → ℝ}
    (hF : ∀ r, Integrable (F r) μ) (hD : ∀ i, Integrable (D i s) μ)
    (hb : Integrable bound μ) (hle : ∀ x r, ‖∑ i, D i r x‖ ≤ bound x)
    (hd : ∀ x r, HasDerivAt (fun t => F t x) (∑ i, D i r x) r) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∑ i, ∫ x, D i s x ∂μ) s := by
  have hint := integrable_finsetSum Finset.univ (fun i _ => hD i)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun r x => ∑ i, D i r x) (s := Set.univ) univ_mem
    (Eventually.of_forall fun r => (hF r).aestronglyMeasurable) (hF s)
    hint.aestronglyMeasurable (Eventually.of_forall fun x r _ => hle x r) hb
    (Eventually.of_forall fun x r _ => hd x r)
  rw [integral_finsetSum Finset.univ (fun i _ => hD i)] at h
  exact h.2

/-- An integrable scalar weight times an almost everywhere bounded, measurable vector
has integral norm at most the L¹ norm of the weight times the vector bound. -/
public theorem norm_integral_smul_le_of_ae_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : α → ℝ} {u : α → E} {C : ℝ}
    (hw : Integrable w μ) (hu : AEStronglyMeasurable u μ) (hb : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) :
    ‖∫ x, w x • u x ∂μ‖ ≤ (∫ x, ‖w x‖ ∂μ) * C := by
  have hint := hw.smul_bdd C hu hb
  calc
    _ ≤ ∫ x, ‖w x • u x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖w x‖ * C ∂μ := by
      apply integral_mono_ae hint.norm (hw.norm.mul_const C)
      filter_upwards [hb] with x hx
      exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    _ = _ := integral_mul_const C _

/-- Weighted averages with uniformly bounded, pointwise continuous values vary
continuously with a real parameter. -/
public theorem continuous_integral_smul_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : α → ℝ}
    {f : ℝ → α → E} {C : ℝ}
    (hw : Integrable w μ) (hm : ∀ s, AEStronglyMeasurable (fun x => w x • f s x) μ)
    (hb : ∀ s x, ‖f s x‖ ≤ C) (hc : ∀ x, Continuous (fun s => f s x)) :
    Continuous (fun s => ∫ x, w x • f s x ∂μ) := by
  refine continuous_of_dominated (F := fun s x => w x • f s x)
    (bound := fun x => ‖w x‖ * C) hm ?_ (hw.norm.mul_const C) ?_
  · exact fun s => ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb s x) (norm_nonneg _)
  · exact ae_of_all _ fun x => (hc x).const_smul (w x)

end MeasureTheory
