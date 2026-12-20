/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.MeasureTheory.Function.LpConvergence

/-!
# Lᵖ convergence of representatives

Use the same completeness theorem for scalar, Banach-valued and finite
product targets. Projection estimates below use the supremum norm.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace BareFunction

/-! ### MemLp from convergence -/

section General

variable {E : Type*} [NormedAddCommGroup E]

@[deprecated_arg hp _hp (since := "2026-12-15")]
theorem memLp_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {f : ℕ → α → E} {g : α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0)) :
    MemLp g p μ := by
  obtain ⟨n, hn⟩ := (hfg.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h : MemLp (f n - g) p μ := hn
  simpa only [sub_sub_cancel] using (hf_memLp n).sub h

theorem ae_eq_of_tendsto_eLpNorm_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g₁ g₂ : α → E}
    (h1 : Tendsto (fun n => eLpNorm (f n - g₁) p μ) atTop (nhds 0))
    (h2 : Tendsto (fun n => eLpNorm (f n - g₂) p μ) atTop (nhds 0)) :
    g₁ =ᵐ[μ] g₂ := by
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm hp₀ h1)
    (tendstoInMeasure_of_tendsto_eLpNorm hp₀ h2)

/-- Completeness expressed directly in terms of representatives. -/
@[deprecated_arg hp_top _hp_top (since := "2026-12-15")]
theorem scalar_cauchy_to_limit
    [SecondCountableTopology E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (_hp_top : p ≠ ⊤)
    {f : ℕ → α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hf_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (f nm.1 - f nm.2) p μ) atTop (nhds 0)) :
    ∃ g : α → E,
      MemLp g p μ ∧
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0) := by
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨g, h⟩ := exists_tendstoInLp_of_cauchy_eLpNorm hf_memLp hf_cauchy
  exact ⟨g, h.memLp, h.tendsto_eLpNorm⟩

end General

/-! ### Component-wise results for Pi-valued functions -/

section PiComponent

variable {d : ℕ}

/-- Pi sup norm ≤ sum of component norms (pointwise). -/
private theorem pi_norm_le_sum_norms (f : Fin d → ℝ) :
    ‖f‖ ≤ ∑ i : Fin d, ‖f i‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).mpr ?_
  exact fun j => Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)

/-- Vector eLpNorm ≤ sum of component eLpNorms for Pi-valued functions.
Uses `eLpNorm_mono_real` for the pointwise bound together with
`eLpNorm_sum_le` for ℝ-valued functions, avoiding Pi instance synthesis. -/
theorem eLpNorm_pi_le_sum_component
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : α → (Fin d → ℝ)}
    (hF_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm F p μ ≤ ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
  calc eLpNorm F p μ
      ≤ eLpNorm (fun x => ∑ i : Fin d, ‖F x i‖) p μ :=
        eLpNorm_mono_real
          ((aemeasurable_pi_iff.mpr fun i => (hF_comp_aesm i).aemeasurable).aestronglyMeasurable)
          fun x => pi_norm_le_sum_norms (F x)
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖F x i‖) p μ := by
        let g : Fin d → α → ℝ := fun i x => ‖F x i‖
        suffices h : ∀ (s : Finset (Fin d)),
            eLpNorm (∑ i ∈ s, g i) p μ ≤ ∑ i ∈ s, eLpNorm (g i) p μ by
          have hg_eq : (fun x => ∑ i : Fin d, ‖F x i‖) = ∑ i : Fin d, g i := by
            ext x; simp [g, Finset.sum_apply]
          rw [hg_eq]; simp only [g]; exact h Finset.univ
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [eLpNorm_zero]
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          calc eLpNorm (g a + ∑ i ∈ s, g i) p μ
              ≤ eLpNorm (g a) p μ + eLpNorm (∑ i ∈ s, g i) p μ :=
                eLpNorm_add_le hp1
            _ ≤ eLpNorm (g a) p μ + ∑ i ∈ s, eLpNorm (g i) p μ := by gcongr
    _ = ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
        congr 1; ext i; exact eLpNorm_norm _ (hF_comp_aesm i)

/-- Each component of a Pi-valued AEStronglyMeasurable function is AEStronglyMeasurable.
For `Fin d → ℝ` (NOT `EuclideanSpace`), `continuous_apply` works directly. -/
theorem aestronglyMeasurable_pi_component
    {F : α → (Fin d → ℝ)} (hF : AEStronglyMeasurable F μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => F x i) μ :=
  Continuous.comp_aestronglyMeasurable (continuous_apply i) hF

/-- AEStronglyMeasurable for a Pi-valued function from its components. -/
theorem aestronglyMeasurable_pi_of_components
    {F : α → (Fin d → ℝ)}
    (hF_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable F μ :=
  (aemeasurable_pi_iff.mpr fun i => (hF_comp i).aemeasurable).aestronglyMeasurable

/-- Component eLpNorm ≤ vector eLpNorm for Pi types.
For `Fin d → ℝ` with the sup norm, `‖f i‖ ≤ ‖f‖` is `norm_le_pi_norm`. -/
theorem eLpNorm_pi_component_le
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (i : Fin d) :
    eLpNorm (fun x => F x i) p μ ≤ eLpNorm F p μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · exact eLpNorm_mono (aestronglyMeasurable_pi_component hF i)
      fun x => norm_le_pi_norm (f := F x) i
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

/-- For `F : α → (Fin d → ℝ)` in Lp, each component is in Lp. -/
theorem memLp_pi_component
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (hF : MemLp F p μ) (i : Fin d) :
    MemLp (fun x => F x i) p μ :=
  lt_of_le_of_lt (eLpNorm_pi_component_le i) hF.eLpNorm_lt_top

/-- Vector eLpNorm convergence → component eLpNorm convergence.
Uses `eLpNorm_pi_component_le` via an explicit function equality to avoid
expensive defeq checks. -/
theorem tendsto_eLpNorm_pi_component
    {p : ℝ≥0∞}
    {G : ℕ → α → (Fin d → ℝ)} {Gext : α → (Fin d → ℝ)}
    (hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0))
    (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ) atTop (nhds 0) := by
  -- Key: (fun x => G n x i - Gext x i) = (fun x => (G n x - Gext x) i)
  -- This is definitionally true for Fin d → ℝ (Pi subtraction), but we make it
  -- explicit to avoid expensive defeq checks inside tendsto_of_tendsto.
  have hle : ∀ n, eLpNorm (fun x => G n x i - Gext x i) p μ ≤
      eLpNorm (fun x => G n x - Gext x) p μ := by
    intro n
    -- Rewrite LHS to match eLpNorm_pi_component_le's input
    change eLpNorm (fun x => (G n - Gext) x i) p μ ≤ _
    exact eLpNorm_pi_component_le i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_tendsto (fun _ => zero_le) hle

/-- Product-valued convergence includes convergence of every coordinate. -/
@[deprecated_arg hp_top _hp_top (since := "2026-12-15")]
theorem exists_pi_limit_of_cauchy_eLpNorm
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (_hp_top : p ≠ ⊤)
    {G : ℕ → α → (Fin d → ℝ)}
    (hG_memLp : ∀ n, MemLp (G n) p μ)
    (hG_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ) atTop (nhds 0)) :
    ∃ Gext : α → (Fin d → ℝ),
      MemLp Gext p μ ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) p μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ)
          atTop (nhds 0) := by
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨g, h⟩ := exists_tendstoInLp_of_cauchy_eLpNorm hG_memLp hG_cauchy
  exact ⟨g, h.memLp, fun i => memLp_pi_component h.memLp i, h.tendsto_eLpNorm,
    fun i => tendsto_eLpNorm_pi_component h.tendsto_eLpNorm i⟩

end PiComponent

end BareFunction
