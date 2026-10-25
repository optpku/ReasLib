module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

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
