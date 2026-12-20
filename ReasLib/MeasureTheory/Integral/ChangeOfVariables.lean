/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Changes of variables in real integrals

For a continuously differentiable substitution `g` on a closed
interval, integrating `f (g x) * deriv g x` gives the oriented
integral of `f` between the images of the endpoints. The integrand
`f` is assumed continuous on a closed interval containing the image.

For `h > 0`, the affine substitution `u = (t + a) * h` takes the
positive half-line to the tail above `a * h`. An integrable function
on that tail pulls back to an integrable function, with the factor
`h` giving equality of the respective integrals.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

/-- A continuously differentiable change of variables on a closed interval transforms
the integral of a continuous function on an interval containing its image, with the
ordinary derivative as the substitution factor. -/
theorem intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc
    {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b)
    (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a b))
    (hf_cont : ContinuousOn f (Set.Icc c d))
    (hg_maps : Set.MapsTo g (Set.Icc a b) (Set.Icc c d)) :
    ∫ x in a..b, f (g x) * deriv g x = ∫ s in g a..g b, f s := by
  classical
  by_cases hlt : a < b
  · have hcont_g : ContinuousOn g (Set.uIcc a b) := by
      simpa [Set.uIcc_of_le hab] using hg_diff.continuousOn
    have hdiff_on : DifferentiableOn ℝ g (Set.Icc a b) :=
      hg_diff.differentiableOn_one
    have hderiv :
        ∀ x ∈ Set.Ioo (min a b) (max a b),
          HasDerivWithinAt g (derivWithin g (Set.Icc a b) x) (Set.Ioi x) x := by
      intro x hx
      have hx' : x ∈ Set.Ioo a b := by
        simpa [min_eq_left hab, max_eq_right hab] using hx
      have hxIcc : x ∈ Set.Icc a b := ⟨hx'.1.le, hx'.2.le⟩
      have hdiffWithin : DifferentiableWithinAt ℝ g (Set.Icc a b) x := hdiff_on x hxIcc
      have hnhds : Set.Icc a b ∈ 𝓝 x := Icc_mem_nhds hx'.1 hx'.2
      have hdiffAt : DifferentiableAt ℝ g x := hdiffWithin.differentiableAt hnhds
      have hderivAt : HasDerivAt g (deriv g x) x := hdiffAt.hasDerivAt
      have hderivWithin : HasDerivWithinAt g (deriv g x) (Set.Ioi x) x :=
        hderivAt.hasDerivWithinAt
      have hderiv_eq : derivWithin g (Set.Icc a b) x = deriv g x :=
        derivWithin_of_mem_nhds hnhds
      simpa [hderiv_eq] using hderivWithin
    have hcont_deriv :
        ContinuousOn (derivWithin g (Set.Icc a b)) (Set.uIcc a b) := by
      have h' :=
        hg_diff.continuousOn_derivWithin (uniqueDiffOn_Icc hlt)
          (by simp : (1 : WithTop ℕ∞) ≤ (1 : WithTop ℕ∞))
      simpa [Set.uIcc_of_le hab] using h'
    have hcont_f : ContinuousOn f (g '' Set.uIcc a b) := by
      refine hf_cont.mono ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.Icc a b := by
        simpa [Set.uIcc_of_le hab] using hx
      exact hg_maps hx'
    have hmain :
        (∫ x in a..b, f (g x) * derivWithin g (Set.Icc a b) x) =
          ∫ s in g a..g b, f s := by
      simpa [Function.comp] using
        (intervalIntegral.integral_comp_mul_deriv'' (a := a) (b := b)
          (f := g) (f' := derivWithin g (Set.Icc a b)) (g := f)
          hcont_g hderiv hcont_deriv hcont_f)
    have hderiv_ae :
        ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
          f (g x) * derivWithin g (Set.Icc a b) x = f (g x) * deriv g x := by
      refine (ae_uIoc_iff).2 ?_
      refine ⟨?_, ?_⟩
      · have h_ne_b : ∀ᵐ x ∂volume, x ≠ b := by
          simp [ae_iff, measure_singleton]
        refine h_ne_b.mono ?_
        intro x hxne hxIoc
        have hxIoo : x ∈ Set.Ioo a b :=
          ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxne⟩
        have h_eq : derivWithin g (Set.Icc a b) x = deriv g x :=
          derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)
        simp [h_eq]
      · have hnot : ¬ b < a := not_lt_of_ge hab
        simp [Set.Ioc_eq_empty hnot]
    have hcongr :
        ∫ x in a..b, f (g x) * derivWithin g (Set.Icc a b) x =
          ∫ x in a..b, f (g x) * deriv g x := by
      refine intervalIntegral.integral_congr_ae hderiv_ae
    calc
      ∫ x in a..b, f (g x) * deriv g x =
          ∫ x in a..b, f (g x) * derivWithin g (Set.Icc a b) x := by
            symm
            exact hcongr
      _ = ∫ s in g a..g b, f s := hmain
  · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst hEq
    simp

namespace MeasureTheory

/-- For `h > 0`, integrability of `f` on `(ah, ∞)` gives integrability of
`t ↦ h * f ((t + a) * h)` on `(0, ∞)`. -/
lemma integrableOn_Ioi_zero_affine {f : ℝ → ℝ} {h a : ℝ}
    (hh : 0 < h) (hintTail : IntegrableOn f (Set.Ioi (a * h))) :
    IntegrableOn (fun t ↦ h * f ((t + a) * h)) (Set.Ioi (0 : ℝ)) := by
  -- First scale the translated tail `Ioi a` onto the physical tail `Ioi (a * h)`.
  have hscaled : IntegrableOn (fun u : ℝ ↦ f (u * h)) (Set.Ioi a) :=
    (integrableOn_Ioi_comp_mul_right_iff f a hh).2 hintTail
  have hpreimage : ((fun t : ℝ ↦ t + a) ⁻¹' Set.Ioi a) = Set.Ioi (0 : ℝ) := by
    ext t
    simp
  -- Then translate `Ioi 0` to `Ioi a`, which preserves Lebesgue measure.
  have htranslate :
      IntegrableOn ((fun u : ℝ ↦ f (u * h)) ∘ fun t : ℝ ↦ t + a)
        ((fun t : ℝ ↦ t + a) ⁻¹' Set.Ioi a) volume :=
    ((measurePreserving_add_right volume a).integrableOn_comp_preimage
      ((Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding)
      (f := fun u : ℝ ↦ f (u * h)) (s := Set.Ioi a)).2 hscaled
  -- The outside scalar `h` does not affect integrability.
  change Integrable (fun t ↦ h * f ((t + a) * h)) (volume.restrict (Set.Ioi (0 : ℝ)))
  simpa [IntegrableOn, Function.comp, hpreimage, mul_add, add_comm, add_left_comm, add_assoc]
    using htranslate.const_mul h

/-- For `h > 0` and `f` integrable on `(ah, ∞)`, the affine substitution
`u = (t + a) * h` with weight `h` transforms the integral on `(0, ∞)` into the integral on `(ah, ∞)`. -/
lemma integral_Ioi_zero_affine {f : ℝ → ℝ} {h a : ℝ}
    (hh : 0 < h) (_hintTail : IntegrableOn f (Set.Ioi (a * h))) :
    ∫ t in Set.Ioi (0 : ℝ), h * f ((t + a) * h) = ∫ u in Set.Ioi (a * h), f u := by
  have hpreimage : ((fun t : ℝ ↦ t + a) ⁻¹' Set.Ioi a) = Set.Ioi (0 : ℝ) := by
    ext t
    simp
  -- Translate the zero-based tail back to `Ioi a` before applying the scaling change of variables.
  have hshift :
      ∫ t in Set.Ioi (0 : ℝ), h * f ((t + a) * h) =
        ∫ u in Set.Ioi a, h * f (u * h) := by
    simpa [hpreimage, mul_add, add_comm, add_left_comm, add_assoc] using
      (measurePreserving_add_right volume a).setIntegral_preimage_emb
        ((Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding)
        (fun u : ℝ ↦ h * f (u * h)) (Set.Ioi a)
  -- Finish with the standard multiplicative change of variables on `Ioi`.
  calc
    ∫ t in Set.Ioi (0 : ℝ), h * f ((t + a) * h) = ∫ u in Set.Ioi a, h * f (u * h) := hshift
    _ = h * ∫ u in Set.Ioi a, f (u * h) := by rw [integral_const_mul]
    _ = h * (h⁻¹ * ∫ u in Set.Ioi (a * h), f u) := by
          rw [MeasureTheory.integral_comp_mul_right_Ioi f a hh]
          simp [smul_eq_mul]
    _ = ∫ u in Set.Ioi (a * h), f u := by
          calc
            h * (h⁻¹ * ∫ u in Set.Ioi (a * h), f u)
                = (h * h⁻¹) * ∫ u in Set.Ioi (a * h), f u := by ring
            _ = ∫ u in Set.Ioi (a * h), f u := by simp [hh.ne']

end MeasureTheory
