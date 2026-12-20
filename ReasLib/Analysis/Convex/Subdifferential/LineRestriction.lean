/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LineRestriction
public import ReasLib.Analysis.Convex.Subdifferential.AffineChange
import ReasLib.Analysis.Convex.Integral
import ReasLib.Analysis.Convex.Measure
import ReasLib.Analysis.Convex.SubdifferentialExistence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Comparing convex functions along a line by their subgradients

For two closed proper convex scalar functions that vanish at zero, inclusion of the
first function's supporting slopes in the second's gives agreement on an open segment
where the first function is finite. The shared slopes identify the derivatives almost
everywhere, so integrating gives equal increments. Closedness gives equality at one
when the open segment is the unit segment.

For convex functions on real coordinate spaces, the module uses a line restriction
from a common finite anchor to a target in the first function's effective domain.
When the anchor lies in the relative interior of that domain, inclusion of the
subgradient sets of the normalized functions gives equal increments to the target.
-/

public section

namespace ERealConvex

open MeasureTheory
open scoped Topology

private theorem scalar_deriv_eq_supportingSlope
    (F : (Fin 1 → ℝ) → EReal) (hproper : ProperConvexFunctionOn Set.univ F)
    {τ u ξ : ℝ} (hu : u ∈ Set.Ioo 0 τ)
    (hDom : Set.Ioo 0 τ ⊆ ERealFunction.scalarEffectiveDomain F)
    (hsub : dotProductEquiv ℝ (Fin 1) (fun _ => ξ) ∈
      subgradientInequalitySet F (fun _ => u))
    (hdiff : DifferentiableAt ℝ (fun v : ℝ => (F (fun _ : Fin 1 => v)).toReal) u) :
    deriv (fun v : ℝ => (F (fun _ : Fin 1 => v)).toReal) u = ξ := by
  let profile := fun v : ℝ => (F (fun _ : Fin 1 => v)).toReal
  have hfinite (v : ℝ) (hv : v ∈ Set.Ioo 0 τ) :
      (profile v : EReal) = F (fun _ => v) :=
    EReal.coe_toReal (ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp (hDom hv)))
      (hproper.2.2 _ (Set.mem_univ _))
  have hmin : IsLocalMin (fun v => profile v - ξ * (v - u)) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    have h := (mem_subgradientInequalitySet.mp hsub) (fun _ => v)
    have hdot : dotProductEquiv ℝ (Fin 1) (fun _ => ξ)
        ((fun _ : Fin 1 => v) - (fun _ => u)) = ξ * (v - u) := by
      simp [dotProductEquiv, dotProduct, Pi.sub_apply]
    rw [hdot, ← hfinite u hu, ← hfinite v hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    simp only [sub_self, mul_zero, sub_zero]
    linarith
  have hd := (hdiff.hasDerivAt.sub (((hasDerivAt_id u).sub_const u).const_mul ξ)).deriv
  change deriv (fun v => profile v - ξ * (v - u)) u = deriv profile u - ξ * 1 at hd
  rw [mul_one] at hd
  exact sub_eq_zero.mp (hd.symm.trans hmin.deriv_eq_zero)

private theorem scalar_eqOn_Ioo_of_subgradients_subset
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn Set.univ F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn Set.univ G)
    {τ : ℝ} (hTauPos : 0 < τ)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : Set.Ioo 0 τ ⊆ ERealFunction.scalarEffectiveDomain F)
    (hLineSubset : ∀ t : ℝ,
      {ξ : ℝ | dotProductEquiv ℝ (Fin 1) (fun _ => ξ) ∈
        subgradientInequalitySet F (fun _ => t)} ⊆
      {ξ : ℝ | dotProductEquiv ℝ (Fin 1) (fun _ => ξ) ∈
        subgradientInequalitySet G (fun _ => t)}) :
    ∀ u ∈ Set.Ioo 0 τ, F (fun _ => u) = G (fun _ => u) := by
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := ℝ) (M := ℝ)).symm
  have he : (fun t : ℝ => e t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    ext t i
    simp [e]
  have hcommon (u : ℝ) (hu : u ∈ Set.Ioo 0 τ) :
      ∃ ξ : ℝ, dotProductEquiv ℝ (Fin 1) (fun _ => ξ) ∈
          subgradientInequalitySet F (fun _ => u) ∧
        dotProductEquiv ℝ (Fin 1) (fun _ => ξ) ∈
          subgradientInequalitySet G (fun _ => u) := by
    have huInt : u ∈ interior (ERealFunction.scalarEffectiveDomain F) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hDomF)
    have hpre : u ∈ interior (e.toHomeomorph ⁻¹' effective_domain F) := by
      change u ∈ interior ((fun t : ℝ => e t) ⁻¹' effective_domain F)
      rw [he, ← effectiveDomain_univ_eq_effective_domain]
      exact huInt
    rw [← e.toHomeomorph.preimage_interior] at hpre
    change e u ∈ interior (effective_domain F) at hpre
    rw [congrFun he u] at hpre
    obtain ⟨L, hL⟩ := subdifferential_nonempty_at_interior_point F _
      ((convexFunctionOn_univ_iff_is_convex_function F).mp hproperF.1) hpre
    let v := (dotProductEquiv ℝ (Fin 1)).symm L
    have hv : (fun _ : Fin 1 => v 0) = v := by
      funext i
      rw [Subsingleton.elim i 0]
    have hF : dotProductEquiv ℝ (Fin 1) (fun _ => v 0) ∈
        subgradientInequalitySet F (fun _ => u) := by
      rw [hv, LinearEquiv.apply_symm_apply]
      exact (mem_subdifferential_iff_mem_inequalitySet.mp hL).2
    exact ⟨v 0, hF, hLineSubset u hF⟩
  have hDomG : Set.Ioo 0 τ ⊆ ERealFunction.scalarEffectiveDomain G := by
    intro u hu
    obtain ⟨ξ, _, hG⟩ := hcommon u hu
    exact ERealFunction.mem_scalarEffectiveDomain.mpr (lt_top_iff_ne_top.mpr
      (finiteAt_of_subdiff_nonempty G hproperG _ ⟨_, hG⟩).1)
  refine scalar_eqOn_Ioo_of_increment_eq_of_zero F G hclosedF hproperF hclosedG
    hproperG hF0 hG0 hDomF hDomG ?_
  intro s hs t ht
  have hcF := scalarToReal_convexOn_Ioo hTauPos F hproperF hDomF
  have hcG := scalarToReal_convexOn_Ioo hTauPos G hproperG hDomG
  have hs' : s ∈ interior (Set.Ioo (0 : ℝ) τ) := by simpa only [interior_Ioo] using hs
  have ht' : t ∈ interior (Set.Ioo (0 : ℝ) τ) := by simpa only [interior_Ioo] using ht
  rw [hcF.sub_eq_intervalIntegral_rightDeriv hs' ht',
      hcG.sub_eq_intervalIntegral_rightDeriv hs' ht']
  have hsubset : Set.uIoc s t ⊆ Set.Ioo (0 : ℝ) τ := by
    intro u hu
    exact ⟨(lt_min hs.1 ht.1).trans hu.1, hu.2.trans_lt (max_lt hs.2 ht.2)⟩
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hcF.ae_differentiableAt,
    ae_restrict_of_ae_restrict_of_subset hsubset hcG.ae_differentiableAt,
    ae_restrict_mem measurableSet_uIoc] with u hdF hdG hu
  obtain ⟨ξ, hF, hG⟩ := hcommon u (hsubset hu)
  rw [hdF.derivWithin (uniqueDiffWithinAt_Ioi u), hdG.derivWithin (uniqueDiffWithinAt_Ioi u),
    scalar_deriv_eq_supportingSlope F hproperF (hsubset hu) hDomF hF hdF,
    scalar_deriv_eq_supportingSlope G hproperG (hsubset hu) hDomG hG hdG]

/-- Supporting-slope inclusion for two closed proper convex scalar functions normalized at zero
forces agreement on the open cutoff segment when the first function is finite there and the
second is finite at the cutoff. The segment is empty at cutoff zero. -/
lemma scalar_eqOn_Ioo_of_subgradients_subset_at_cutoff
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    {τ : ℝ} (hTauNonneg : 0 ≤ τ) (_hTauLeOne : τ ≤ 1)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain F)
    (_hTauDomG : τ ∈ ERealFunction.scalarEffectiveDomain G)
    (hLineSubset :
      ∀ t : ℝ,
        {ξ : ℝ |
          dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet F (fun _ : Fin 1 => t)} ⊆
          {ξ : ℝ |
            dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet G (fun _ : Fin 1 => t)}) :
    ∀ u ∈ Set.Ioo (0 : ℝ) τ, F (fun _ : Fin 1 => u) = G (fun _ : Fin 1 => u) := by
  by_cases hτ : τ = 0
  · subst τ
    exact fun u hu => (lt_asymm hu.1 hu.2).elim
  · exact scalar_eqOn_Ioo_of_subgradients_subset F G hclosedF hproperF hclosedG hproperG
      (lt_of_le_of_ne hTauNonneg (Ne.symm hτ)) hF0 hG0 hDomF hLineSubset

/-- If the first of two closed proper convex scalar functions normalized at zero is finite on
the open unit segment and its supporting slopes are included in those of the second, the
functions agree at one. -/
lemma scalar_eq_one_of_subgradients_subset
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ERealFunction.scalarEffectiveDomain F)
    (hLineSubset :
      ∀ t : ℝ,
        {ξ : ℝ |
          dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet F (fun _ : Fin 1 => t)} ⊆
          {ξ : ℝ |
            dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet G (fun _ : Fin 1 => t)}) :
    F (fun _ : Fin 1 => 1) = G (fun _ : Fin 1 => 1) := by
  exact scalar_eq_one_of_eqOn_Ioo F G hclosedF hproperF hclosedG hproperG hF0 hG0
    (scalar_eqOn_Ioo_of_subgradients_subset F G hclosedF hproperF hclosedG hproperG
      zero_lt_one hF0 hG0 hDomF hLineSubset)

/-- Inclusion of the supporting-slope fibers of two closed proper convex functions normalized at a
common finite anchor gives equal normalized values at a target in the first effective domain,
when the anchor is in the relative interior of that domain. -/
lemma translatedDifference_eq_at_target_of_subgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x0 y : Fin n → ℝ)
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hx0FiniteG : g x0 ≠ (⊤ : EReal) ∧ g x0 ≠ (⊥ : EReal))
    (hyDomF : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))
    (hTranslatedSubset : ∀ z : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt f x0) z) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt g x0) z)) :
    translatedDifferenceFunctionAt f x0 (y - x0) =
      translatedDifferenceFunctionAt g x0 (y - x0) := by
  let A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun s => (s 0) • (y - x0)
      map_add' := by intro s t; simp [add_smul]
      map_smul' := by intro r s; simp [smul_smul] }
  let F : (Fin 1 → ℝ) → EReal := fun s => translatedDifferenceFunctionAt f x0 (A s)
  let G : (Fin 1 → ℝ) → EReal := fun s => translatedDifferenceFunctionAt g x0 (A s)
  obtain ⟨hclosedLineF, hproperLineF, hF0⟩ :=
    translatedLine_closedProper_zero f x0 A hclosedF hproperF hx0FiniteF
  obtain ⟨hclosedLineG, hproperLineG, hG0⟩ :=
    translatedLine_closedProper_zero g x0 A hclosedG hproperG hx0FiniteG
  have hA1 : A (fun _ : Fin 1 => 1) = y - x0 := by simp [A]
  have hDomF0 : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F :=
    ERealFunction.mem_scalarEffectiveDomain.mpr (by simpa only [show F (fun _ => 0) = 0 from hF0] using
      (show (0 : EReal) < ⊤ by simp))
  have hDomF1 : (1 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F := by
    have hyTop := mem_effectiveDomain_imp_ne_top hyDomF
    have hnegBaseTop : -f x0 ≠ (⊤ : EReal) := by simpa using hx0FiniteF.2
    apply ERealFunction.mem_scalarEffectiveDomain.mpr
    apply lt_top_iff_ne_top.mpr
    simpa [F, hA1, translatedDifferenceFunctionAt, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] using EReal.add_ne_top hyTop hnegBaseTop
  have hDomF : Set.Ioo (0 : ℝ) 1 ⊆ ERealFunction.scalarEffectiveDomain F :=
    fun u hu => (scalarEffectiveDomain_convex F hproperLineF.1).ordConnected.out
      hDomF0 hDomF1 ⟨hu.1.le, hu.2.le⟩
  have hEq := scalar_eq_one_of_subgradients_subset F G hclosedLineF hproperLineF
    hclosedLineG hproperLineG hF0 hG0 hDomF
    (translatedLine_subgradients_subset f g x0 A hx0FiniteF hx0FiniteG hproperF hproperG
      hx0ri hTranslatedSubset)
  simpa only [F, G, hA1] using hEq

end ERealConvex
