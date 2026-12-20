/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import ReasLib.Probability.Kernel.RowwiseFinite

/-!
# Measurable integrals against rowwise finite kernels

Integrating a jointly measurable, extended nonnegative function against the
kernel row at its first coordinate gives a measurable function of that coordinate
when every row measure is finite. The proof starts with constant multiples of
indicators of measurable sets in the product and extends to nonnegative functions
by approximation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

private theorem measurable_lintegral_indicator_const_of_finite
    (κ : Kernel Ω₁ Ω₂) (hκ : ∀ ω₁, IsFiniteMeasure (κ ω₁)) {t : Set (Ω₁ × Ω₂)}
    (ht : MeasurableSet t) (c : ℝ≥0∞) :
    Measurable (fun ω₁ ↦ ∫⁻ ω₂, t.indicator (fun _ ↦ c) (ω₁, ω₂) ∂κ ω₁) := by
  simp_rw [lintegral_indicator_const_comp measurable_prodMk_left ht c]
  exact Measurable.const_mul (measurable_kernel_prodMk_left_of_finite ht hκ) c

-- Joint measurability gives measurable sections by composition with `Prod.mk ω₁`.
-- For indicators, measurability of the section mass extends from measurable rectangles
-- to all measurable sets by a π-λ argument. Additivity yields the result for simple
-- functions, and monotone convergence passes it to general nonnegative functions.
/-- For a rowwise finite kernel `κ` and a jointly measurable extended nonnegative function
`f`, the fiber integral `ω₁ ↦ ∫⁻ ω₂, f (ω₁, ω₂) ∂κ ω₁` is measurable. -/
theorem measurable_lintegral_prod_right_of_rowwise_finite
    (κ : Kernel Ω₁ Ω₂) (hκ : IsFiniteTransitionKernel κ) {f : Ω₁ × Ω₂ → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun ω₁ ↦ ∫⁻ ω₂, f (ω₁, ω₂) ∂κ ω₁) := by
  let F : ℕ → SimpleFunc (Ω₁ × Ω₂) ℝ≥0∞ := SimpleFunc.eapprox f
  have hF : ∀ x, ⨆ n, F n x = f x := SimpleFunc.iSup_eapprox_apply hf
  simp only [Prod.forall] at hF
  simp_rw [← hF]
  have h_iSup :
      ∀ ω₁, (∫⁻ ω₂, ⨆ n, F n (ω₁, ω₂) ∂κ ω₁) = ⨆ n, ∫⁻ ω₂, F n (ω₁, ω₂) ∂κ ω₁ := by
    intro ω₁
    rw [lintegral_iSup]
    · intro n
      exact (F n).measurable.comp measurable_prodMk_left
    · intro i j hij ω₂
      exact SimpleFunc.monotone_eapprox f hij (ω₁, ω₂)
  simp_rw [h_iSup]
  refine Measurable.iSup fun n ↦ ?_
  refine SimpleFunc.induction
    (motive := fun g ↦ Measurable (fun (ω₁ : Ω₁) ↦ ∫⁻ (ω₂ : Ω₂), g (ω₁, ω₂) ∂κ ω₁))
    ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    exact measurable_lintegral_indicator_const_of_finite κ hκ.isFiniteMeasure ht c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
        (fun ω₁ ↦ ∫⁻ ω₂, g₁ (ω₁, ω₂) + g₂ (ω₁, ω₂) ∂κ ω₁) =
          (fun ω₁ ↦ ∫⁻ ω₂, g₁ (ω₁, ω₂) ∂κ ω₁) +
            fun ω₁ ↦ ∫⁻ ω₂, g₂ (ω₁, ω₂) ∂κ ω₁ := by
      ext1 ω₁
      rw [Pi.add_apply]
      have hg₁ : Measurable (fun ω₂ ↦ g₁ (ω₁, ω₂)) :=
        g₁.measurable.comp measurable_prodMk_left
      exact lintegral_add_left hg₁ (fun ω₂ ↦ g₂ (ω₁, ω₂))
    rw [h_add]
    exact Measurable.add hm₁ hm₂

end ProbabilityTheory.Kernel
