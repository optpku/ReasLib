/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Derivatives at endpoints of a closed interval

For a real function continuous on a nondegenerate closed interval and
differentiable in its interior, an inward one-sided limit of the ordinary
derivative gives differentiability within the interval at the endpoint.
The within-interval derivative is equal to that limit. When the function
has an ordinary derivative at an endpoint, the within-interval derivative
agrees with it.
-/

open Set Filter
open scoped Topology

/-- A right-hand limit of the derivative determines differentiability within a
nondegenerate closed interval and the derivative there at its left endpoint. -/
public theorem deriv_at_left_endpoint_of_tendsto {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) a ∧
      derivWithin f (Set.Icc a b) a = L := by
  have hcont' : ContinuousWithinAt f (Set.Ioo a b) a := by
    have hconta : ContinuousWithinAt f (Set.Icc a b) a :=
      hcont a ⟨le_rfl, hab.le⟩
    exact hconta.mono Set.Ioo_subset_Icc_self
  have hderiv_Ici : HasDerivWithinAt f L (Set.Ici a) a := by
    have hs : Set.Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont' hs hlim
  have hderiv_Icc : HasDerivWithinAt f L (Set.Icc a b) a := by
    refine hderiv_Ici.mono ?_
    intro x hx
    exact hx.1
  have hUD : UniqueDiffWithinAt ℝ (Set.Icc a b) a :=
    (uniqueDiffOn_Icc hab) _ ⟨le_rfl, hab.le⟩
  refine ⟨hderiv_Icc.differentiableWithinAt, ?_⟩
  exact hderiv_Icc.derivWithin hUD

/-- A left-hand limit of the derivative determines differentiability within a
nondegenerate closed interval and the derivative there at its right endpoint. -/
public theorem deriv_at_right_endpoint_of_tendsto {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) b ∧
      derivWithin f (Set.Icc a b) b = L := by
  have hcont' : ContinuousWithinAt f (Set.Ioo a b) b := by
    have hcontb : ContinuousWithinAt f (Set.Icc a b) b :=
      hcont b ⟨hab.le, le_rfl⟩
    exact hcontb.mono Set.Ioo_subset_Icc_self
  have hderiv_Iic : HasDerivWithinAt f L (Set.Iic b) b := by
    have hs : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont' hs hlim
  have hderiv_Icc : HasDerivWithinAt f L (Set.Icc a b) b := by
    refine hderiv_Iic.mono ?_
    intro x hx
    exact hx.2
  have hUD : UniqueDiffWithinAt ℝ (Set.Icc a b) b :=
    (uniqueDiffOn_Icc hab) _ ⟨hab.le, le_rfl⟩
  refine ⟨hderiv_Icc.differentiableWithinAt, ?_⟩
  exact hderiv_Icc.derivWithin hUD


/-- The derivative within the closed interval at the left endpoint equals the usual
derivative when `f` is differentiable there. -/
public lemma derivWithin_left_eq_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hfa : DifferentiableAt ℝ f a) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) a = deriv f a := by
  have h := hfa.hasDerivAt
  have hwithin : HasDerivWithinAt f (deriv f a) (Set.Icc a b) a := by
    simpa [h.deriv] using h.hasDerivWithinAt (s := Set.Icc a b)
  have hUD :
      UniqueDiffWithinAt ℝ (Set.Icc a b) a :=
    (uniqueDiffOn_Icc h₁) _ ⟨le_rfl, h₁.le⟩
  exact hwithin.derivWithin hUD

/-- The derivative within the closed interval at the right endpoint equals the usual
derivative when `f` is differentiable there. -/
public lemma derivWithin_right_eq_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hfb : DifferentiableAt ℝ f b) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) b = deriv f b := by
  have h := hfb.hasDerivAt
  have hwithin : HasDerivWithinAt f (deriv f b) (Set.Icc a b) b := by
    simpa [h.deriv] using h.hasDerivWithinAt (s := Set.Icc a b)
  have hUD :
      UniqueDiffWithinAt ℝ (Set.Icc a b) b :=
    (uniqueDiffOn_Icc h₁) _ ⟨h₁.le, le_rfl⟩
  exact hwithin.derivWithin hUD
