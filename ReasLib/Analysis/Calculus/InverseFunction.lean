/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Topology.Order.Interval
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Order.MonotoneContinuity

public section

/-- An inverse branch of an injective differentiable real function on an open interval
is continuous at the image of each point in its domain. -/
lemma Real.continuousAt_inverse_of_injOn
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    ContinuousAt g (f x0) := by
  obtain ⟨p, q, hpx0, hx0q, hIcc_subset_I, hMaps_f⟩ :=
    ContinuousAt.exists_Icc_subset_and_mapsTo f I J x0
      (hdiff.hasDerivAt (hI_open.mem_nhds hx0)).continuousAt
      (hI_open.mem_nhds hx0) (hJ_open.mem_nhds hy0)
  have hpq : p ≤ q := le_of_lt (lt_trans hpx0 hx0q)
  have hcontIcc : ContinuousOn f (Set.Icc p q) := (hdiff.continuousOn).mono hIcc_subset_I
  have horder :
      StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc' hpq
      (hdiff.continuousOn.mono hIcc_subset_I) (hinj.mono hIcc_subset_I)
  have hS_nhds : f '' Set.Icc p q ∈ nhds (f x0) :=
    Real.image_Icc_mem_nhds_of_strictMonoOn_or_strictAntiOn
      f p q x0 hpx0 hx0q hcontIcc horder
  have hOrderAndImage :
      (MonotoneOn g (f '' Set.Icc p q) ∨ AntitoneOn g (f '' Set.Icc p q)) ∧
        g '' (f '' Set.Icc p q) ∈ nhds x0 :=
    Real.inverse_orderOn_image_Icc_and_image_mem_nhds
      f g I J x0 p q hpx0 hx0q hIcc_subset_I hMaps_f hleft hright horder
  have hgfx0 : g (f x0) = x0 := hleft hx0 hy0
  have hImage_nhds_gfx0 : g '' (f '' Set.Icc p q) ∈ nhds (g (f x0)) := by
    simpa [hgfx0] using hOrderAndImage.2
  rcases hOrderAndImage.1 with hmono | hanti
  · exact continuousAt_of_monotoneOn_of_image_mem_nhds hmono hS_nhds hImage_nhds_gfx0
  · have hmonoNeg : MonotoneOn (fun y => -g y) (f '' Set.Icc p q) := by
      intro y hy z hz hyz
      have hzy : g z ≤ g y := hanti hy hz hyz
      linarith
    have hnegImage :
        (fun y => -g y) '' (f '' Set.Icc p q) ∈
          nhds ((fun y => -g y) (f x0)) := by
      have hnegImage' :
          (fun t : ℝ => -t) '' (g '' (f '' Set.Icc p q)) ∈ nhds (-(g (f x0))) :=
        (Homeomorph.neg ℝ).isOpenMap.image_mem_nhds hImage_nhds_gfx0
      simpa [Set.image_image, Function.comp] using hnegImage'
    have hcontNeg : ContinuousAt (fun y => -g y) (f x0) :=
      continuousAt_of_monotoneOn_of_image_mem_nhds hmonoNeg hS_nhds hnegImage
    have hcontG : ContinuousAt (fun y => -(-g y)) (f x0) :=
      continuous_neg.continuousAt.comp hcontNeg
    simpa using hcontG

/-- An inverse branch of an injective differentiable real function on an open interval
has derivative equal to the reciprocal of the nonzero derivative of the function. -/
lemma Real.hasDerivAt_inverse_of_injOn
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    HasDerivAt g (deriv f x0)⁻¹ (f x0) := by
  have hcont : ContinuousAt g (f x0) :=
    Real.continuousAt_inverse_of_injOn
      f g I J x0 hinj hI_open hI_interval hx0 hdiff hJ_open hy0 hMapsInv hleft hright
  have hfd : HasDerivAt f (deriv f x0) x0 :=
    DifferentiableOn.hasDerivAt hdiff (hI_open.mem_nhds hx0)
  have hfg : ∀ᶠ y in nhds (f x0), f (g y) = y :=
    Filter.mem_of_superset (hJ_open.mem_nhds hy0) (fun _ hy => hright hy)
  have hgfx0 : g (f x0) = x0 := hleft hx0 hy0
  have hfd_at_g : HasDerivAt f (deriv f x0) (g (f x0)) := by
    simpa [hgfx0] using hfd
  exact HasDerivAt.of_local_left_inverse hcont hfd_at_g hderiv_ne hfg

/-- An inverse branch of an injective differentiable real function between open intervals
is differentiable at the image of a point with nonzero derivative, with reciprocal derivative. -/
theorem Real.differentiableAt_inverse_and_deriv
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hJ_interval : Convex ℝ J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    DifferentiableAt ℝ g (f x0) ∧ deriv g (f x0) = 1 / deriv f x0 := by
  have hgd : HasDerivAt g (deriv f x0)⁻¹ (f x0) :=
    Real.hasDerivAt_inverse_of_injOn
      f g I J x0 hinj hI_open hI_interval hx0 hdiff hderiv_ne hJ_open hy0 hMapsInv hleft hright
  constructor
  · exact hgd.differentiableAt
  · have hInv : (deriv f x0)⁻¹ = 1 / deriv f x0 := by
      rw [one_div]
    exact hgd.deriv.trans hInv

/-- A continuously differentiable map on an open subset of real coordinate space with
invertible derivative has open inverse neighborhoods and a differentiable inverse branch
whose derivative is the inverse continuous linear map. -/
theorem ContDiffOn.exists_local_inverse_of_fderiv_equiv
    {n : ℕ}
    {E : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x0 : Fin n → ℝ}
    (hE_open : IsOpen E)
    (hcont : ContDiffOn ℝ 1 f E)
    (hx0 : x0 ∈ E)
    (f0 : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hderiv : fderiv ℝ f x0 = (f0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    ∃ U V : Set (Fin n → ℝ),
      IsOpen U ∧ IsOpen V ∧ x0 ∈ U ∧ U ⊆ E ∧ f x0 ∈ V ∧
      Set.BijOn f U V ∧
      ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
        Set.MapsTo g V U ∧ Set.LeftInvOn g f U ∧ Set.RightInvOn g f V ∧
        DifferentiableAt ℝ g (f x0) ∧
        fderiv ℝ g (f x0) =
          ((f0.symm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  have hcontAt : ContDiffAt ℝ 1 f x0 :=
    hcont.contDiffAt (hE_open.mem_nhds hx0)
  have hfderivAt :
      HasFDerivAt f
        ((f0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) x0 := by
    have hfd0 : HasFDerivAt f (fderiv ℝ f x0) x0 :=
      (hcontAt.differentiableAt (by simp)).hasFDerivAt
    simpa [hderiv] using hfd0
  have hfStrict :
      HasStrictFDerivAt f
        ((f0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) x0 :=
    hcontAt.hasStrictFDerivAt' hfderivAt (by simp)
  let e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    hfStrict.toOpenPartialHomeomorph f
  let U : Set (Fin n → ℝ) := e.source ∩ E
  let V : Set (Fin n → ℝ) := e '' U
  have hx0_source : x0 ∈ e.source := by
    simpa [e] using hfStrict.mem_toOpenPartialHomeomorph_source (f := f)
  have hU_open : IsOpen U := by
    exact (e.open_source).inter hE_open
  have hU_subset_source : U ⊆ e.source := by
    exact Set.inter_subset_left
  have hV_open : IsOpen V := by
    exact e.isOpen_image_of_subset_source hU_open hU_subset_source
  have hx0_U : x0 ∈ U := by
    exact ⟨hx0_source, hx0⟩
  have hU_subset_E : U ⊆ E := by
    exact Set.inter_subset_right
  have hfx0_V : f x0 ∈ V := by
    have : e x0 ∈ V := ⟨x0, hx0_U, rfl⟩
    simpa [e] using this
  have hBijOn : Set.BijOn f U V := by
    have hInjOnU : Set.InjOn (e : (Fin n → ℝ) → (Fin n → ℝ)) U :=
      (e.injOn.mono hU_subset_source)
    have hBijOn_e : Set.BijOn (e : (Fin n → ℝ) → (Fin n → ℝ)) U V := by
      simpa [V] using hInjOnU.bijOn_image
    simpa [e] using hBijOn_e
  refine ⟨U, V, hU_open, hV_open, hx0_U, hU_subset_E, hfx0_V, hBijOn, ?_⟩
  refine ⟨e.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyV
    rcases hyV with ⟨x, hxU, rfl⟩
    have hx_source : x ∈ e.source := hU_subset_source hxU
    have hy_target : e x ∈ e.target := e.map_source hx_source
    refine ⟨e.symm_mapsTo hy_target, ?_⟩
    have hleft : e.symm (e x) = x := e.left_inv hx_source
    simpa [hleft] using hxU.2
  · intro x hxU
    have hx_source : x ∈ e.source := hU_subset_source hxU
    have hleft : e.symm (e x) = x := e.left_inv hx_source
    simpa [e] using hleft
  · intro y hyV
    rcases hyV with ⟨x, hxU, rfl⟩
    have hx_source : x ∈ e.source := hU_subset_source hxU
    have hy_target : e x ∈ e.target := e.map_source hx_source
    simpa [e] using e.right_inv hy_target
  · have hstrict_g :
        HasStrictFDerivAt e.symm
          (((f0.symm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
          (f x0) := by
      simpa [e, HasStrictFDerivAt.localInverse_def] using
        (hfStrict.to_localInverse (f := f) (f' := f0) (a := x0))
    exact hstrict_g.differentiableAt
  · have hstrict_g :
        HasStrictFDerivAt e.symm
          (((f0.symm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
          (f x0) := by
      simpa [e, HasStrictFDerivAt.localInverse_def] using
        (hfStrict.to_localInverse (f := f) (f' := f0) (a := x0))
    exact hstrict_g.hasFDerivAt.fderiv
