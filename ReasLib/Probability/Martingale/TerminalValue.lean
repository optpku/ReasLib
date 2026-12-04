/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.FieldSimp

/-!
# Terminal values of uniformly integrable martingales

On a finite measure space, conditioning a terminal `L¹` class on each level of a
discrete filtration produces a uniformly integrable martingale. If the terminal class
is measurable for the supremum of the filtration, these conditional expectations
converge to it in `L¹`.

This construction is a linear equivalence from terminal `L¹` classes measurable for
the supremum to the submodule of `L¹` processes admitting uniformly integrable
martingale representatives.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory.Filtration

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]
variable (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)

/-- For a finite measure, the real-linear process of conditional expectations of a terminal
`L¹(⨆ n, ℱ n)` class at each filtration level. -/
@[expose] noncomputable def condExpL1Process :
    lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ →ₗ[ℝ] (ℕ → Lp ℝ 1 μ) where
  toFun X := fun n ↦ condExpL1CLM ℝ (ℱ.le n) μ (X : Lp ℝ 1 μ)
  map_add' := by
    intro X Y
    funext n
    exact map_add (condExpL1CLM ℝ (ℱ.le n) μ) (X : Lp ℝ 1 μ) (Y : Lp ℝ 1 μ)
  map_smul' := by
    intro c X
    funext n
    exact map_smul (condExpL1CLM ℝ (ℱ.le n) μ) c (X : Lp ℝ 1 μ)

/-- A quotient-level process is a uniformly integrable `ℱ`-martingale if it admits an actual
uniformly integrable martingale representative. -/
@[expose] def IsUIMartingaleLp (f : ℕ → Lp ℝ 1 μ) : Prop :=
  ∃ X : ℕ → Ω → ℝ, Martingale X ℱ μ ∧ UniformIntegrable X 1 μ ∧
    ∀ n, (f n : Ω → ℝ) =ᵐ[μ] X n

omit [IsFiniteMeasure μ] in
private theorem uniformIntegrable_add {f g : ℕ → Ω → ℝ}
    (hf : UniformIntegrable f 1 μ) (hg : UniformIntegrable g 1 μ) :
    UniformIntegrable (f + g) 1 μ := by
  refine ⟨fun n ↦ (hf.aestronglyMeasurable n).add (hg.aestronglyMeasurable n), ?_, ?_⟩
  · exact hf.unifIntegrable.add hg.unifIntegrable le_rfl
      (fun n ↦ hf.aestronglyMeasurable n) (fun n ↦ hg.aestronglyMeasurable n)
  · rcases hf.2.2 with ⟨Cf, hCf⟩
    rcases hg.2.2 with ⟨Cg, hCg⟩
    refine ⟨Cf + Cg, fun n ↦ ?_⟩
    exact (eLpNorm_add_le (hf.aestronglyMeasurable n) (hg.aestronglyMeasurable n) le_rfl).trans
      (add_le_add (hCf n) (hCg n))

omit [IsFiniteMeasure μ] in
private theorem uniformIntegrable_smul (c : ℝ) {f : ℕ → Ω → ℝ}
    (hf : UniformIntegrable f 1 μ) :
    UniformIntegrable (c • f) 1 μ := by
  refine ⟨fun n ↦ (hf.aestronglyMeasurable n).const_smul c, ?_, ?_⟩
  · by_cases hc : c = 0
    · -- The zero scalar collapses the process to the trivial uniformly integrable martingale.
      subst hc
      simpa only [zero_smul, Pi.zero_def] using
        (uniformIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top
          (MemLp.zero' : MemLp (fun _ : Ω ↦ (0 : ℝ)) 1 μ)).unifIntegrable
    · -- Rescale the uniform-integrability estimates by `‖c‖`.
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ :=
        hf.unifIntegrable (ε := ε / ‖c‖) (div_pos hε (norm_pos_iff.2 hc))
      refine ⟨δ, hδpos, fun n s hs hμs ↦ ?_⟩
      have hsIndicator :
          s.indicator ((c • f) n) = c • s.indicator (f n) := by
        funext x
        by_cases hx : x ∈ s
        · simp [hx, Pi.smul_apply]
        · simp [hx, Pi.smul_apply]
      have hmul : ‖c‖ * (ε / ‖c‖) = ε := by
        field_simp [hc]
      calc
        eLpNorm (s.indicator ((c • f) n)) 1 μ
            = eLpNorm (c • s.indicator (f n)) 1 μ := by
              rw [hsIndicator]
        _ = ‖c‖ₑ * eLpNorm (s.indicator (f n)) 1 μ := by
              rw [eLpNorm_const_smul]
        _ ≤ ‖c‖ₑ * ENNReal.ofReal (ε / ‖c‖) := by
              simpa [mul_comm] using mul_le_mul_left (hδ n s hs hμs) ‖c‖ₑ
        _ = ENNReal.ofReal ε := by
              rw [← ofReal_norm, ← ENNReal.ofReal_mul]
              · rw [hmul]
              · exact norm_nonneg _
  · -- The uniform `L¹` bound scales linearly under scalar multiplication.
    rcases hf.2.2 with ⟨C, hC⟩
    refine ⟨‖c‖₊ * C, fun n ↦ ?_⟩
    calc
      eLpNorm ((c • f) n) 1 μ = ‖c‖ₑ * eLpNorm (f n) 1 μ := by
        rw [Pi.smul_apply, eLpNorm_const_smul]
      _ ≤ ‖c‖ₑ * C := by
        simpa [mul_comm] using mul_le_mul_left (hC n) ‖c‖ₑ
      _ = ↑(‖c‖₊ * C) := by
        rw [enorm_eq_nnnorm]
        rfl

/-- The real submodule of `L¹`-valued processes admitting a uniformly integrable
`ℱ`-martingale representative. -/
@[expose] def uiMartingaleSubmodule : Submodule ℝ (ℕ → Lp ℝ 1 μ) where
  carrier := {f | IsUIMartingaleLp μ ℱ f}
  zero_mem' := by
    exact ⟨0, martingale_zero ℝ ℱ μ,
      uniformIntegrable_const le_rfl ENNReal.one_ne_top MemLp.zero,
      fun _ ↦ Lp.coeFn_zero ℝ 1 μ⟩
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨F, hFmart, hFui, hF⟩
    rcases hg with ⟨G, hGmart, hGui, hG⟩
    refine ⟨F + G, hFmart.add hGmart, uniformIntegrable_add (μ := μ) hFui hGui, fun n ↦ ?_⟩
    -- Upgrade the representative-wise equality to the sum process.
    filter_upwards [Lp.coeFn_add (f n) (g n), hF n, hG n] with ω hfg hFω hGω
    simp only [Pi.add_apply, hfg, hFω, hGω]
  smul_mem' := by
    intro c f hf
    rcases hf with ⟨F, hFmart, hFui, hF⟩
    refine ⟨c • F, hFmart.smul c, uniformIntegrable_smul (μ := μ) c hFui, fun n ↦ ?_⟩
    -- The scalar multiple is represented coordinatewise by the scalar multiple witness.
    filter_upwards [Lp.coeFn_smul c (f n), hF n] with ω hfω hFω
    simp only [Pi.smul_apply, hfω, hFω]

/-- The conditional-expectation process agrees almost everywhere at each time with the
function-valued conditional expectation of its terminal class. -/
theorem condExpL1Process_ae_eq (X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ) (n : ℕ) :
    (condExpL1Process μ ℱ X n : Ω → ℝ) =ᵐ[μ] μ[(X : Ω → ℝ) | ℱ n] := by
  -- This is the basic bridge from `condExpL1CLM` to the ordinary conditional expectation.
  have hXint : Integrable (X : Ω → ℝ) μ :=
    L1.integrable_coeFn (X : Lp ℝ 1 μ)
  have h := condExp_ae_eq_condExpL1CLM (ℱ.le n) hXint
  rw [Integrable.toL1_coeFn (X : Lp ℝ 1 μ) hXint] at h
  exact h.symm

/-- The conditional-expectation process of each terminal class has a uniformly integrable
martingale representative. -/
theorem condExpL1Process_isUIMartingale (X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ) :
    ∃ g : ℕ → Ω → ℝ, Martingale g ℱ μ ∧ UniformIntegrable g 1 μ ∧
      ∀ n, (condExpL1Process μ ℱ X n : Ω → ℝ) =ᵐ[μ] g n := by
  -- Use the honest conditional-expectation martingale as the witness process.
  have hXint : Integrable (X : Ω → ℝ) μ :=
    L1.integrable_coeFn (X : Lp ℝ 1 μ)
  refine ⟨fun n ↦ μ[(X : Ω → ℝ) | ℱ n], martingale_condExp (X : Ω → ℝ) ℱ μ,
    hXint.uniformIntegrable_condExp_filtration, fun n ↦ ?_⟩
  exact condExpL1Process_ae_eq (μ := μ) (ℱ := ℱ) X n

private theorem condExpL1Process_mem_uiMartingaleSubmodule (X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ) :
    condExpL1Process μ ℱ X ∈ uiMartingaleSubmodule μ ℱ :=
  condExpL1Process_isUIMartingale μ ℱ X

/-- An `L¹` process admits a uniformly integrable martingale representative exactly when it
is the conditional-expectation process of a terminal `L¹(ℱ∞)` class. -/
theorem mem_uiMartingaleSubmodule_iff_exists_terminalValue (f : ℕ → Lp ℝ 1 μ) :
    f ∈ uiMartingaleSubmodule μ ℱ ↔
      ∃ X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ, ∀ n, f n = condExpL1Process μ ℱ X n := by
  constructor
  · intro hf
    rcases hf with ⟨g, hgmart, hgui, hg⟩
    rcases hgui.2.2 with ⟨R, hR⟩
    have hlimitMemLp : MemLp (ℱ.limitProcess g μ) 1 μ :=
      hgmart.submartingale.memLp_limitProcess hR
    -- Package the canonical limit process as a terminal `L¹(ℱ∞)` class.
    have hlimitAEMeas :
        AEStronglyMeasurable[⨆ n, ℱ n] (ℱ.limitProcess g μ) μ :=
      (MeasureTheory.Filtration.stronglyMeasurable_limitProcess
        (f := g) (ℱ := ℱ) (μ := μ)).aestronglyMeasurable
    have htoLpAEMeas :
        AEStronglyMeasurable[⨆ n, ℱ n]
          ((MemLp.toLp (ℱ.limitProcess g μ) hlimitMemLp : Lp ℝ 1 μ) : Ω → ℝ) μ :=
      hlimitAEMeas.congr (MemLp.coeFn_toLp hlimitMemLp).symm
    let X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ :=
      ⟨MemLp.toLp (ℱ.limitProcess g μ) hlimitMemLp, htoLpAEMeas⟩
    refine ⟨X, fun n ↦ ?_⟩
    apply Lp.ext
    -- Identify the given representative with the conditional expectation of its limit.
    exact (hg n).trans <|
      (hgmart.ae_eq_condExp_limitProcess hgui n).trans <|
        (condExp_congr_ae (MemLp.coeFn_toLp hlimitMemLp).symm).trans <|
          (condExpL1Process_ae_eq (μ := μ) (ℱ := ℱ) X n).symm
  · rintro ⟨X, hX⟩
    have hf : f = condExpL1Process μ ℱ X := funext hX
    -- Reduce membership to the already constructed terminal-value martingale.
    simpa [hf] using condExpL1Process_mem_uiMartingaleSubmodule μ ℱ X

/-- For a finite measure, the conditional-expectation process of a terminal
`L¹(⨆ n, ℱ n)` class converges in ambient `L¹` to that class. -/
theorem tendsto_condExpL1Process (X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ) :
    Tendsto (fun n => condExpL1Process μ ℱ X n) atTop (𝓝 (X : Lp ℝ 1 μ)) := by
  have hXmeas : AEStronglyMeasurable[⨆ n, ℱ n] (X : Ω → ℝ) μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp X.property
  have hXint : Integrable (X : Ω → ℝ) μ :=
    L1.integrable_coeFn (X : Lp ℝ 1 μ)
  have hleSup : (⨆ n, ℱ n) ≤ ‹MeasurableSpace Ω› :=
    iSup_le fun n ↦ ℱ.le n
  have hsup :
      μ[(X : Ω → ℝ) | ⨆ n, ℱ n] =ᵐ[μ] (X : Ω → ℝ) :=
    condExp_of_aestronglyMeasurable' (m := ⨆ n, ℱ n)
      (μ := μ) hleSup hXmeas hXint
  have hcondExp :
      Tendsto
        (fun n => eLpNorm ((condExpL1Process μ ℱ X n : Ω → ℝ) - (X : Ω → ℝ)) 1 μ)
        atTop (𝓝 0) := by
    -- Rewrite the conditional-expectation martingale through Lévy's upward theorem.
    refine (MeasureTheory.tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ)
      (g := (X : Ω → ℝ))).congr ?_
    intro n
    apply eLpNorm_congr_ae
    exact ((condExpL1Process_ae_eq (μ := μ) (ℱ := ℱ) X n).sub hsup.symm).symm
  simpa only [Lp.toLp_coeFn] using
    Lp.tendsto_Lp_of_tendsto_eLpNorm
      (X : Ω → ℝ) (Lp.memLp (X : Lp ℝ 1 μ)) hcondExp

private theorem condExpL1Process_injective :
    Function.Injective (condExpL1Process μ ℱ) := by
  intro X Y hXY
  apply Subtype.ext
  -- The same `L¹` martingale sequence cannot converge to two different limits.
  exact tendsto_nhds_unique (tendsto_condExpL1Process μ ℱ X) <|
    by simpa [hXY] using tendsto_condExpL1Process μ ℱ Y

/-- The linear conditional-expectation map from terminal `L¹(ℱ∞)` classes into the submodule
of processes admitting uniformly integrable `ℱ`-martingale representatives. -/
@[expose] noncomputable def condExpL1ToUIMartingale :
    lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ →ₗ[ℝ] uiMartingaleSubmodule μ ℱ where
  toFun X := ⟨condExpL1Process μ ℱ X,
    condExpL1Process_isUIMartingale μ ℱ X⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    exact (condExpL1Process μ ℱ).map_add X Y
  map_smul' := by
    intro c X
    apply Subtype.ext
    exact (condExpL1Process μ ℱ).map_smul c X

/-- For a finite measure, coordinatewise conditional expectation gives a linear equivalence
from terminal `L¹(ℱ∞)` classes to the submodule of processes admitting uniformly integrable
`ℱ`-martingale representatives. -/
noncomputable def condExpL1LinearEquiv :
    lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ ≃ₗ[ℝ] uiMartingaleSubmodule μ ℱ := by
  refine LinearEquiv.ofBijective (condExpL1ToUIMartingale μ ℱ) ?_
  constructor
  · intro X Y hXY
    exact condExpL1Process_injective μ ℱ (by
      simpa [condExpL1ToUIMartingale] using congrArg Subtype.val hXY)
  · intro f
    rcases (mem_uiMartingaleSubmodule_iff_exists_terminalValue μ ℱ f.1).mp f.2 with
      ⟨X, hX⟩
    refine ⟨X, ?_⟩
    apply Subtype.ext
    funext n
    exact (hX n).symm

/-- The linear equivalence is induced by the canonical conditional-expectation process map. -/
theorem condExpL1LinearEquiv_apply (X : lpMeas ℝ ℝ (⨆ n, ℱ n) 1 μ) :
    condExpL1LinearEquiv μ ℱ X =
      condExpL1ToUIMartingale μ ℱ X := by
  unfold condExpL1LinearEquiv
  exact LinearEquiv.ofBijective_apply _ X

end MeasureTheory.Filtration
