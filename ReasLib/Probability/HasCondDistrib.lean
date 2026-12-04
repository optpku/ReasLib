/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
-/

module

public import ReasLib.Probability.Kernel.MapWithInput
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Transformations of conditional distributions

A conditional law of `Y` given `X` is characterized by disintegrating the
joint law of `(X, Y)`. Applying a jointly measurable map `g` to that pair
gives the conditional law of `g(X, Y)` by pushing forward the kernel at each
conditioning value `x` along `y ↦ g(x, y)`. The module identifies such kernels
with the canonical conditional distribution almost everywhere under the law of
`X` in the finite standard Borel setting.

Independence gives a constant conditional law. In particular, for independent
real variables `U` and `X`, the conditional law of `a * X + U` given `X = x`
is the law of `U` translated by `a * x`, almost everywhere in `x`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.HasCondDistrib

universe u v w z

variable {Ω : Type u} {α : Type v} {β : Type w} {γ : Type z}
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {P : Measure Ω} [SFinite P]
variable {X : Ω → α} {Y : Ω → β} {κ : Kernel α β} [IsSFiniteKernel κ]

omit [SFinite P] [IsSFiniteKernel κ] in
/-- Under a finite measure `P`, a finite kernel realizing the conditional distribution of `Y`
given `X` agrees with `condDistrib Y X P` almost everywhere under `P.map X`, provided the
codomain of `Y` is a nonempty standard Borel space. -/
theorem condDistrib_ae_eq [StandardBorelSpace β] [Nonempty β]
    [IsFiniteMeasure P] [IsFiniteKernel κ] (h : HasCondDistrib Y X κ P) :
    condDistrib Y X P =ᵐ[P.map X] κ :=
  condDistrib_ae_eq_of_measure_eq_compProd X h.aemeasurable_snd h.map_eq

/-- For an s-finite measure `P` and an s-finite kernel `κ` realizing the conditional distribution
of `Y` given `X`, the conditional distribution of `g X Y` given `X` is obtained by applying
the jointly measurable, `X`-dependent transform `g` to `κ`. -/
theorem mapWithInput
    (h : HasCondDistrib Y X κ P) {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) :
    HasCondDistrib (fun ω ↦ g (X ω) (Y ω)) X (Kernel.mapWithInput κ g) P := by
  let F : α × β → α × γ := fun z ↦ (z.1, g z.1 z.2)
  have hF : Measurable F := measurable_fst.prodMk hg
  refine ⟨hF.comp_aemeasurable h.aemeasurable, ?_⟩
  -- Rewrite the transformed pair as a pushforward of the original joint law.
  calc
    P.map (fun ω ↦ (X ω, g (X ω) (Y ω)))
        = (P.map (fun ω ↦ (X ω, Y ω))).map F :=
            (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable h.aemeasurable).symm
    _ = (P.map X ⊗ₘ κ).map F := by rw [h.map_eq]
    _ = P.map X ⊗ₘ Kernel.mapWithInput κ g := by
          ext s hs
          rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs]
          congr with x
          rw [Kernel.mapWithInput_apply κ hg x]
          exact (Measure.map_apply hg.of_uncurry_left (measurable_prodMk_left hs)).symm

end ProbabilityTheory.HasCondDistrib

namespace ProbabilityTheory

universe u v w z

/-- For a finite measure `μ`, an a.e. measurable `Y`, and a jointly measurable `g`, the
conditional distribution of `ω ↦ g (X ω) (Y ω)` given `X` is the pushforward of the conditional
distribution of `Y` given `X` through `y ↦ g x y`, for almost every conditioning value `x` under `μ.map X`. -/
theorem condDistrib_mapWithInput
    {Ω : Type u} {α : Type v} {β : Type w} {γ : Type z}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hY : AEMeasurable Y μ)
    {g : α → β → γ} (hg : Measurable (Function.uncurry g)) :
    condDistrib (fun ω ↦ g (X ω) (Y ω)) X μ =ᵐ[μ.map X]
      Kernel.mapWithInput (condDistrib Y X μ) g := by
  by_cases hX : AEMeasurable X μ
  · have hcond : HasCondDistrib Y X (condDistrib Y X μ) μ :=
      ⟨hX.prodMk hY, (compProd_map_condDistrib (X := X) hY).symm⟩
    have hmap := hcond.mapWithInput hg
    unfold Kernel.mapWithInput at hmap ⊢
    exact hmap.condDistrib_ae_eq
  · simp [Measure.map_of_not_aemeasurable hX, Filter.EventuallyEq]

/-- If `X` and `Y` are a.e. measurable and independent under a finite measure `P`, the
conditional distribution of `Y` given `X` is realized by the constant kernel with value
`P.map Y`. -/
theorem IndepFun.hasCondDistrib_const
    {Ω : Type u} {α : Type v} {β : Type w}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    HasCondDistrib Y X (Kernel.const α (P.map Y)) P := by
  refine ⟨hX.prodMk hY, ?_⟩
  rw [Measure.compProd_const, hXY.map_prod_eq_prod_map_map hX hY]

/-- If the a.e. measurable real variables `U` and `X` are independent under a finite measure
`P`, the conditional distribution of `a * X + U` given `X` is the law of `U` translated
by `a * x`, for almost every conditioning value `x` under `P.map X`. -/
theorem condDistrib_affine_of_indepFun
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X U : Ω → ℝ}
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) (a : ℝ) (hUX : IndepFun U X P) :
    condDistrib (fun ω ↦ a * X ω + U ω) X P =ᵐ[P.map X]
      fun x ↦ (P.map U).map (fun u ↦ a * x + u) := by
  have hg : Measurable (Function.uncurry (fun x u : ℝ ↦ a * x + u)) := by
    change Measurable (fun z : ℝ × ℝ ↦ a * z.1 + z.2)
    fun_prop
  have hmap := (hUX.symm.hasCondDistrib_const hX hU).mapWithInput hg
  have : IsFiniteKernel (Kernel.mapWithInput (Kernel.const ℝ (P.map U))
      (fun x u : ℝ ↦ a * x + u)) := by
    unfold Kernel.mapWithInput
    infer_instance
  filter_upwards [hmap.condDistrib_ae_eq] with x hx
  rw [hx, Kernel.mapWithInput_apply _ hg, Kernel.const_apply]

end ProbabilityTheory
