/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Conditional distributions under independence

For independent, almost everywhere measurable random variables under a finite measure,
the conditional distribution of one given the other is realized by the constant kernel
at its marginal law. In the real-valued case, conditioning `X + Y` on `X = x` gives
the convolution of the Dirac measure at `x` with the law of `Y`, for almost every
`x` under the law of `X`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If `X` and `Y` are independent and almost everywhere measurable under a finite measure `P`,
the constant kernel with value `P.map Y` realizes the conditional distribution of `Y` given `X`. -/
theorem IndepFun.hasCondDistrib
    {α : Type v} {β : Type w} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    HasCondDistrib Y X (Kernel.const α (P.map Y)) P := by
  refine ⟨hX.prodMk hY, ?_⟩
  rw [Measure.compProd_const]
  exact IndepFun.map_prod_eq_prod_map_map hX hY hXY

/-- For independent real-valued `X` and `Y` that are almost everywhere measurable under a finite
measure `P`, the conditional distribution of `X + Y` given `X` is the additive convolution
`Measure.dirac x ∗ P.map Y` for `P.map X`-almost every `x`. -/
theorem condDistrib_add_of_indepFun
    (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) :
    condDistrib (X + Y) X P =ᵐ[P.map X] fun x ↦ Measure.dirac x ∗ P.map Y := by
  have hadd : Measurable (Function.uncurry (fun x y : ℝ ↦ x + y)) := by
    exact measurable_fst.add measurable_snd
  -- Transport the joint law through addition, then use uniqueness of the conditional kernel.
  have hcond : condDistrib (X + Y) X P =ᵐ[P.map X]
      Kernel.mapWithInput (Kernel.const ℝ (P.map Y)) (fun x y ↦ x + y) := by
    have hmap := (hXY.hasCondDistrib hX hY).mapWithInput hadd
    unfold Kernel.mapWithInput at hmap ⊢
    exact hmap.condDistrib_ae_eq
  filter_upwards [hcond] with x hx
  rw [hx, Kernel.mapWithInput_apply _ hadd, Kernel.const_apply, Measure.dirac_conv]

end ProbabilityTheory
