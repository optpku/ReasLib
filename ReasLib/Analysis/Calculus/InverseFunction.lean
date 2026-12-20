/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Order.Interval
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverse functions on real intervals and coordinate spaces

An inverse branch of an injective differentiable real function on an open
interval is continuous at each image point in its domain. A nonzero
derivative gives the reciprocal derivative formula. The module includes
versions within order-connected sets and constructs a local `C¹` inverse
when a `C¹` real function has nonzero derivative at the base point.

For a `C¹` map on an open set in real coordinate space, an invertible
Fréchet derivative gives a local bijection between open neighborhoods.
The derivative of the inverse at the image point is the inverse linear
map.
-/

open scoped Topology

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
invertible derivative admits open inverse neighborhoods and a differentiable inverse branch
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
    refine ⟨OpenPartialHomeomorph.mapsTo_symm e hy_target, ?_⟩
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


/-- For strictly monotone maps between order-connected real sets, a within derivative
with nonzero value transports to the reciprocal derivative of the inverse on the image set. -/
lemma Real.hasDerivWithinAt_inverseOn {I J : Set ℝ} {f : ℝ → ℝ} {x0 f'x0 : ℝ}
    (hI : Set.OrdConnected I) (hJ : Set.OrdConnected J)
    (hmono : StrictMonoOn f I) (hmap : Set.MapsTo f I J) (hsurj : Set.SurjOn f I J)
    (hx0 : x0 ∈ I)
    (hdiff : HasDerivWithinAt f f'x0 I x0) (hzero : f'x0 ≠ 0) :
    HasDerivWithinAt (fun y => Function.invFunOn f I y) (f'x0)⁻¹ J (f x0) := by
  classical
  -- use the inverse restricted to `I`
  set g : ℝ → ℝ := fun y => Function.invFunOn f I y
  have hinj : Set.InjOn f I := hmono.injOn
  have hbij : Set.BijOn f I J := ⟨hmap, hinj, hsurj⟩
  have hInvOn : Set.InvOn g f I J := hbij.invOn_invFunOn
  have hleft : Set.LeftInvOn g f I := hInvOn.left
  have hright : Set.RightInvOn g f J := hInvOn.right
  have hx0' : g (f x0) = x0 := hleft hx0
  have hg_maps : Set.MapsTo g J I := hsurj.mapsTo_invFunOn
  have hx0J : f x0 ∈ J := hmap hx0
  have hfg : ∀ᶠ y in 𝓝[J] (f x0), f (g y) = y := by
    refine (eventually_mem_nhdsWithin).mono ?_
    intro y hy
    exact hright hy
  -- continuity of `g` on intervals (the inverse is continuous on the image interval)
  have hg_cont : ContinuousWithinAt g J (f x0) := by
    have himage : f '' I = J := by
      refine Set.Subset.antisymm ?_ ?_
      · exact hmap.image_subset
      · intro y hyJ
        rcases hsurj hyJ with ⟨x, hxI, rfl⟩
        exact ⟨x, hxI, rfl⟩
    have hx0J : f x0 ∈ J := hmap hx0
    -- build the order isomorphism induced by `f`
    let e₀ : I ≃o f '' I := hmono.orderIso f I
    let e : I ≃o J := e₀.trans (Set.orderIsoOfEq _ _ himage)
    have hval : ∀ x : I, (e x : ℝ) = f x := by
      intro x
      rfl
    have hgeq : ∀ y : J, g y = (e.symm y : ℝ) := by
      intro y
      have hyJ : (y : ℝ) ∈ J := y.property
      rcases hsurj hyJ with ⟨x, hxI, hxy⟩
      have hyJ' : f x ∈ J := hmap hxI
      have hgxI : g (f x) ∈ I := hg_maps hyJ'
      have hright' : f (g (f x)) = f x := hright hyJ'
      have hginv : g (f x) = x := hinj hgxI hxI hright'
      have heinv : (e.symm ⟨f x, hyJ'⟩ : I) = ⟨x, hxI⟩ := by
        have htemp := e.left_inv ⟨x, hxI⟩
        -- the value of `e` is given by `f`, so `e ⟨x, hxI⟩ = ⟨f x, hyJ'⟩`
        -- hence its inverse sends `⟨f x, hyJ'⟩` back to `⟨x, hxI⟩`
        have : e ⟨x, hxI⟩ = ⟨f x, hyJ'⟩ := by
          -- `hval` identifies the value of `e`
          apply Subtype.ext
          simp [hval]
        simpa [this] using htemp
      have hheq : (e.symm ⟨f x, hyJ'⟩ : ℝ) = x := by
        simpa using congrArg Subtype.val heinv
      -- replace `y` by `f x` using the surjectivity witness
      have : y = ⟨f x, hyJ'⟩ := by
        apply Subtype.ext
        simpa [Subtype.coe_mk] using hxy.symm
      subst this
      simpa [hheq] using hginv
    -- use the restriction to the subtype `J`
    have hRestr' : Set.domRestrict J g = fun y => (e.symm y : ℝ) := by
      ext y
      simp [Set.domRestrict, hgeq y]
    have hcont_sub :
        ContinuousAt (fun y : J => (e.symm y : ℝ)) ⟨f x0, hx0J⟩ := by
      have hcont :=
        (continuous_subtype_val : Continuous fun x : I => (x : ℝ)).comp
          (e.symm.continuous)
      change ContinuousAt (Subtype.val ∘ e.symm) ⟨f x0, hx0J⟩
      exact hcont.continuousAt
    have hcont_restrict :
        ContinuousAt (Set.domRestrict J g) ⟨f x0, hx0J⟩ := by
      simpa [hRestr'] using hcont_sub
    exact (continuousWithinAt_iff_continuousAt_domRestrict g hx0J).2 hcont_restrict
  -- turn the derivative of `f` into an invertible linear map and apply the inverse function lemma
  have hderiv_g : HasDerivWithinAt g (f'x0)⁻¹ J (f x0) := by
    -- apply `HasFDerivWithinAt.of_local_left_inverse` once the derivative of `f` is upgraded
    let f'equiv : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 f'x0 hzero)
    have hderivCL : HasFDerivWithinAt f (f'equiv : ℝ →L[ℝ] ℝ) I (g (f x0)) := by
      have h := hdiff.hasFDerivWithinAt
      have hlin :
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f'x0) =
            (f'equiv : ℝ →L[ℝ] ℝ) := by
        ext
        simp [f'equiv, ContinuousLinearEquiv.unitsEquivAut, mul_comm,
          ContinuousLinearMap.smulRight_apply]
      have hspan :
          (ContinuousLinearMap.toSpanSingleton ℝ f'x0) =
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f'x0) := by
        ext z
        simp [ContinuousLinearMap.smulRight_apply]
      -- transport the base point using `hx0'`
      simpa [hspan, hlin, hx0'] using h
    have hF :=
      hderivCL.of_local_left_inverse (hg_cont.tendsto_nhdsWithin hg_maps)
        hx0J hfg
    have hF_deriv := hF.hasDerivWithinAt
    simpa [f'equiv, ContinuousLinearEquiv.unitsEquivAut] using hF_deriv
  -- rewrite to the usual derivative statement
  simpa [g] using hderiv_g

/-- A continuously differentiable strictly monotone bijection between
order-connected real sets has a continuously differentiable inverse on its image. -/

lemma Real.contDiffOn_inverseOn {I J : Set ℝ} {f : ℝ → ℝ} (hI : Set.OrdConnected I)
    (hJ : Set.OrdConnected J) (hmono : StrictMonoOn f I) (hmap : Set.MapsTo f I J)
    (hsurj : Set.SurjOn f I J) (hcont : ContDiffOn ℝ 1 f I)
    (hzero : ∀ x ∈ I, derivWithin f I x ≠ 0) :
    ContDiffOn ℝ 1 (fun y => Function.invFunOn f I y) J := by
  classical
  set g : ℝ → ℝ := fun y => Function.invFunOn f I y
  have hinj : Set.InjOn f I := hmono.injOn
  have hbij : Set.BijOn f I J := ⟨hmap, hinj, hsurj⟩
  have hInvOn : Set.InvOn g f I J := hbij.invOn_invFunOn
  have hright : Set.RightInvOn g f J := hInvOn.right
  have hg_maps : Set.MapsTo g J I := hsurj.mapsTo_invFunOn
  -- derivative of the inverse on `J`
  have hderiv_g :
      ∀ y ∈ J, HasDerivWithinAt g (derivWithin f I (g y))⁻¹ J y := by
    intro y hy
    have hyI : g y ∈ I := hg_maps hy
    have hdiff_f : DifferentiableWithinAt ℝ f I (g y) :=
      (hcont.differentiableOn (by decide) _ hyI)
    have hderivf : HasDerivWithinAt f (derivWithin f I (g y)) I (g y) :=
      hdiff_f.hasDerivWithinAt
    have hzero' : derivWithin f I (g y) ≠ 0 := hzero _ hyI
    have hmain := Real.hasDerivWithinAt_inverseOn hI hJ hmono hmap hsurj hyI hderivf hzero'
    have hfg : f (g y) = y := hright hy
    simpa [g, hfg] using hmain
  have hg_cont : ContinuousOn g J := by
    intro y hy
    exact (hderiv_g y hy).continuousWithinAt
  have hJ_eq : J = f '' I := by
    refine Set.Subset.antisymm ?_ hmap.image_subset
    intro y hyJ
    rcases hsurj hyJ with ⟨x, hxI, rfl⟩
    exact ⟨x, hxI, rfl⟩
  have hI_convex : Convex ℝ I := hI.convex
  have hJ_convex : Convex ℝ J := hJ.convex
  by_cases hI_sub : I.Subsingleton
  · -- if `I` is a singleton, the inverse is constant on `J`
    have hJ_sub : J.Subsingleton := by
      have hIm := hI_sub.image f
      simpa [hJ_eq] using hIm
    by_cases hJ_empty : J = ∅
    · simp [hJ_empty]
    · obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ J := Set.nonempty_iff_ne_empty.mpr hJ_empty
      have hconst : Set.EqOn g (fun _ => g y0) J := by
        intro y hy
        have hyI : g y ∈ I := hg_maps hy
        have hy0I : g y0 ∈ I := hg_maps hy0
        exact hI_sub hyI hy0I
      have hconst_diff : ContDiffOn ℝ 1 (fun _ => g y0) J := contDiffOn_const
      exact hconst_diff.congr hconst
  · -- otherwise `I` and `J` have nonempty interior, so unique differentiability holds
    have hIint : (interior I).Nonempty := by
      classical
      rcases (by classical simpa [Set.Subsingleton] using hI_sub :
          ∃ x ∈ I, ∃ y ∈ I, x ≠ y) with ⟨x, hx, y, hy, hxy⟩
      have hlt : x < y ∨ y < x := lt_or_gt_of_ne hxy
      cases hlt with
      | inl hlt =>
          have hIoo : Set.Ioo x y ⊆ I := by
            intro z hz
            exact hI.out hx hy ⟨hz.1.le, hz.2.le⟩
          have hmid : (x + y) / 2 ∈ Set.Ioo x y := by
            constructor <;> linarith
          have hmid_int : (x + y) / 2 ∈ interior (Set.Ioo x y) := by
            simpa using hmid
          exact ⟨(x + y) / 2, (interior_mono hIoo) hmid_int⟩
      | inr hlt =>
          have hIoo : Set.Ioo y x ⊆ I := by
            intro z hz
            exact hI.out hy hx ⟨hz.1.le, hz.2.le⟩
          have hmid : (y + x) / 2 ∈ Set.Ioo y x := by
            constructor <;> linarith
          have hmid_int : (y + x) / 2 ∈ interior (Set.Ioo y x) := by
            simpa using hmid
          have : (interior I).Nonempty := ⟨(y + x) / 2, (interior_mono hIoo) hmid_int⟩
          simpa [add_comm] using this
    have hJ_not_sub : ¬ J.Subsingleton := by
      intro hJ_sub
      have hI_sub' : I.Subsingleton := by
        intro x hx y hy
        have hxJ : f x ∈ J := hmap hx
        have hyJ : f y ∈ J := hmap hy
        have hxy := hJ_sub hxJ hyJ
        exact hinj hx hy hxy
      exact hI_sub hI_sub'
    have hJint : (interior J).Nonempty := by
      classical
      rcases (by classical simpa [Set.Subsingleton] using hJ_not_sub :
          ∃ x ∈ J, ∃ y ∈ J, x ≠ y) with ⟨x, hx, y, hy, hxy⟩
      have hlt : x < y ∨ y < x := lt_or_gt_of_ne hxy
      cases hlt with
      | inl hlt =>
          have hJoo : Set.Ioo x y ⊆ J := by
            intro z hz
            exact hJ.out hx hy ⟨hz.1.le, hz.2.le⟩
          have hmid : (x + y) / 2 ∈ Set.Ioo x y := by
            constructor <;> linarith
          have hmid_int : (x + y) / 2 ∈ interior (Set.Ioo x y) := by
            simpa using hmid
          exact ⟨(x + y) / 2, (interior_mono hJoo) hmid_int⟩
      | inr hlt =>
          have hJoo : Set.Ioo y x ⊆ J := by
            intro z hz
            exact hJ.out hy hx ⟨hz.1.le, hz.2.le⟩
          have hmid : (y + x) / 2 ∈ Set.Ioo y x := by
            constructor <;> linarith
          have hmid_int : (y + x) / 2 ∈ interior (Set.Ioo y x) := by
            simpa using hmid
          have : (interior J).Nonempty := ⟨(y + x) / 2, (interior_mono hJoo) hmid_int⟩
          simpa [add_comm] using this
    have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI_convex hIint
    have hcont_deriv :
        ContinuousOn (fun x => derivWithin f I x) I := by
      have h := (contDiffOn_succ_iff_derivWithin (n := 0) hI_ud).1 hcont
      have hcont0 : ContDiffOn ℝ 0 (fun x => derivWithin f I x) I := h.2.2
      simpa using hcont0
    have hcont_comp :
        ContinuousOn (fun y => derivWithin f I (g y)) J :=
      hcont_deriv.comp hg_cont hg_maps
    have hnonzero : ∀ y ∈ J, derivWithin f I (g y) ≠ 0 := by
      intro y hy
      exact hzero _ (hg_maps hy)
    have hcont_inv :
        ContinuousOn (fun y => (derivWithin f I (g y))⁻¹) J :=
      hcont_comp.inv₀ hnonzero
    have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_convex hJ_convex hJint
    have hderiv_eq :
        Set.EqOn (fun y => derivWithin g J y) (fun y => (derivWithin f I (g y))⁻¹) J := by
      intro y hy
      have huniq : UniqueDiffWithinAt ℝ J y := hJ_ud y hy
      simpa using (hderiv_g y hy).derivWithin huniq
    have hcont_deriv_g :
        ContinuousOn (fun y => derivWithin g J y) J :=
      hcont_inv.congr hderiv_eq
    -- use the characterization of `ContDiffOn` via continuity of the derivative
    have hdiff_g : DifferentiableOn ℝ g J := by
      intro y hy
      exact (hderiv_g y hy).differentiableWithinAt
    have hcont_deriv_g' :
        ContDiffOn ℝ 0 (fun y => derivWithin g J y) J := by
      simpa using hcont_deriv_g
    refine (contDiffOn_succ_iff_derivWithin (n := 0) hJ_ud).2 ?_
    refine ⟨hdiff_g, ?_, hcont_deriv_g'⟩
    intro h
    cases h

/-- A continuously differentiable real function with nonzero derivative at a point
has a local open interval inverse, together with its inverse laws and derivative formula. -/

theorem Real.exists_open_interval_inverse {a b x0 : ℝ} (f : ℝ → ℝ)
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 1 f (Set.Ioo a b))
    (hderiv : derivWithin f (Set.Ioo a b) x0 ≠ 0) :
    ∃ I J : Set ℝ, IsOpen I ∧ x0 ∈ I ∧ I ⊆ Set.Ioo a b ∧ J = f '' I ∧
      Set.InjOn f I ∧ Set.SurjOn f I J ∧
        ∃ g : ℝ → ℝ, Set.MapsTo g J I ∧ Set.SurjOn g J I ∧
          (∀ x ∈ I, g (f x) = x) ∧ (∀ y ∈ J, f (g y) = y) ∧
          ContDiffOn ℝ 1 g J ∧ ∀ y ∈ J, derivWithin g J y =
            (derivWithin f (Set.Ioo a b) (g y))⁻¹ := by
  classical
  have hx0_nhds : Set.Ioo a b ∈ 𝓝 x0 := isOpen_Ioo.mem_nhds hx0
  have hcontAt : ContDiffAt ℝ 1 f x0 := hcont.contDiffAt hx0_nhds
  have hstrict : HasStrictDerivAt f (deriv f x0) x0 :=
    hcontAt.hasStrictDerivAt (by decide)
  have hderiv_eq : derivWithin f (Set.Ioo a b) x0 = deriv f x0 :=
    derivWithin_of_isOpen isOpen_Ioo hx0
  have hderiv' : deriv f x0 ≠ 0 := by simpa [hderiv_eq] using hderiv
  have hIoo_ud : UniqueDiffOn ℝ (Set.Ioo a b) := isOpen_Ioo.uniqueDiffOn
  have hderiv_cont :
      ContinuousOn (fun x => derivWithin f (Set.Ioo a b) x) (Set.Ioo a b) := by
    have h := (contDiffOn_succ_iff_derivWithin (n := 0) hIoo_ud).1 hcont
    simpa using h.2.2
  have hnonzero_open :
      IsOpen (Set.Ioo a b ∩ {x | derivWithin f (Set.Ioo a b) x ≠ 0}) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    rcases hx with ⟨hxioo, hxne⟩
    have hx_nhds : Set.Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxioo
    have hcont : ContinuousAt (fun x => derivWithin f (Set.Ioo a b) x) x := by
      have hcont_within := hderiv_cont x hxioo
      exact hcont_within.continuousAt hx_nhds
    have hne_nhds : {y | y ≠ 0} ∈ 𝓝 (derivWithin f (Set.Ioo a b) x) :=
      isOpen_ne.mem_nhds hxne
    have hpre :
        {x | derivWithin f (Set.Ioo a b) x ≠ 0} ∈ 𝓝 x := hcont.tendsto hne_nhds
    exact Filter.inter_mem hx_nhds hpre
  set φ :=
      (hstrict.hasStrictFDerivAt_equiv hderiv').toOpenPartialHomeomorph f
  have hx0φ : x0 ∈ φ.source :=
    (hstrict.hasStrictFDerivAt_equiv hderiv').mem_toOpenPartialHomeomorph_source
  have hx0fφ : f x0 ∈ φ.target :=
    (hstrict.hasStrictFDerivAt_equiv hderiv').image_mem_toOpenPartialHomeomorph_target
  have hφ_coe : (φ : ℝ → ℝ) = f :=
    (hstrict.hasStrictFDerivAt_equiv hderiv').toOpenPartialHomeomorph_coe (f := f)
  set I := φ.source ∩ (Set.Ioo a b ∩ {x | derivWithin f (Set.Ioo a b) x ≠ 0})
  set J := f '' I
  have hI_open : IsOpen I := φ.open_source.inter hnonzero_open
  have hx0I : x0 ∈ I := by
    refine ⟨hx0φ, ?_⟩
    refine ⟨hx0, ?_⟩
    simpa [hderiv_eq] using hderiv
  have hIsubset : I ⊆ Set.Ioo a b := by
    intro x hx
    exact hx.2.1
  have hsurj : Set.SurjOn f I J := by
    simpa [J] using Set.surjOn_image (s := I) (f := f)
  refine ⟨I, J, ?_⟩
  refine ⟨hI_open, ?_⟩
  refine ⟨hx0I, ?_⟩
  refine ⟨hIsubset, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · -- injectivity of `f` on `I`
    refine (φ.injOn.mono ?_)
    intro x hx
    exact hx.1
  · refine ⟨hsurj, ?_⟩
    -- construct the inverse map and its properties
    have hJ_sub : J ⊆ φ.target := by
      intro y hy
      rcases hy with ⟨x, hxI, rfl⟩
      exact φ.map_source hxI.1
    refine ⟨φ.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hxI, rfl⟩
      have hxsource : x ∈ φ.source := hxI.1
      have hxioo : x ∈ Set.Ioo a b := hxI.2.1
      have htarget : f x ∈ φ.target := by
        have := φ.map_source hxsource
        simpa [hφ_coe] using this
      have hg_source : φ.symm (f x) ∈ φ.source := φ.map_target htarget
      have hleft : φ.symm (f x) = x := by
        have := φ.left_inv hxsource
        simpa [hφ_coe] using this
      have hg_ioo : φ.symm (f x) ∈ Set.Ioo a b := by simpa [hleft] using hxioo
      have hg_deriv :
          derivWithin f (Set.Ioo a b) (φ.symm (f x)) ≠ 0 := by
        have hx_nonzero : derivWithin f (Set.Ioo a b) x ≠ 0 := hxI.2.2
        simpa [hleft] using hx_nonzero
      exact ⟨hg_source, ⟨hg_ioo, hg_deriv⟩⟩
    · intro x hxI
      refine ⟨f x, ?_, ?_⟩
      · exact ⟨x, hxI, rfl⟩
      · have hxsource : x ∈ φ.source := hxI.1
        have hleft := φ.left_inv hxsource
        simpa [hφ_coe] using hleft
    · intro x hxI
      have hxsource : x ∈ φ.source := hxI.1
      have hleft := φ.left_inv hxsource
      simpa [hφ_coe] using hleft
    · intro y hy
      rcases hy with ⟨x, hxI, rfl⟩
      have hxsource : x ∈ φ.source := hxI.1
      have hright := φ.right_inv (φ.map_source hxsource)
      simpa [hφ_coe] using hright
    · -- smoothness of the inverse on `J`
      have hJ_eq : φ.target ∩ φ.symm ⁻¹' I = J := by
        ext y
        constructor
        · intro hy
          set x := φ.symm y
          have hxI : x ∈ I := hy.2
          have hy' : f x = y := by
            have hy_target : y ∈ φ.target := hy.1
            have := φ.right_inv hy_target
            simpa [hφ_coe, x] using this
          exact ⟨x, hxI, hy'⟩
        · intro hy
          rcases hy with ⟨x, hxI, rfl⟩
          have hxsource : x ∈ φ.source := hxI.1
          have hxtarget : f x ∈ φ.target := by
            have := φ.map_source hxsource
            simpa [hφ_coe] using this
          have hleft : φ.symm (f x) = x := by
            have := φ.left_inv hxsource
            simpa [hφ_coe] using this
          have hg_source : φ.symm (f x) ∈ φ.source := φ.map_target hxtarget
          have hg_ioo : φ.symm (f x) ∈ Set.Ioo a b := by simpa [hleft] using hxI.2.1
          have hg_nonzero : derivWithin f (Set.Ioo a b) (φ.symm (f x)) ≠ 0 := by
            have hx_nonzero : derivWithin f (Set.Ioo a b) x ≠ 0 := hxI.2.2
            simpa [hleft] using hx_nonzero
          have hx_pre : φ.symm (f x) ∈ I := by
            exact ⟨hg_source, ⟨hg_ioo, hg_nonzero⟩⟩
          exact ⟨hxtarget, by simpa [hφ_coe] using hx_pre⟩
      have hpre : IsOpen (φ.target ∩ φ.symm ⁻¹' I) :=
        (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hI_open)
      have hJ_open : IsOpen J := by
        simpa [hJ_eq, Set.inter_comm] using hpre
      have hJ_ud : UniqueDiffOn ℝ J := hJ_open.uniqueDiffOn
      have hcont_symm_on : ContDiffOn ℝ 1 φ.symm J := by
        apply (hJ_open.contDiffOn_iff).2
        intro y hy
        rcases hy with ⟨x, hxI, rfl⟩
        have hxsource : x ∈ φ.source := hxI.1
        have hxioo : x ∈ Set.Ioo a b := hxI.2.1
        have hx_nonzero : derivWithin f (Set.Ioo a b) x ≠ 0 := hxI.2.2
        have hdiff_on : DifferentiableOn ℝ f (Set.Ioo a b) :=
          hcont.differentiableOn (by decide)
        have hdiff_within : DifferentiableWithinAt ℝ f (Set.Ioo a b) x :=
          hdiff_on x hxioo
        have hdiff_at : DifferentiableAt ℝ f x :=
          hdiff_within.differentiableAt (isOpen_Ioo.mem_nhds hxioo)
        have hderiv_target : HasDerivAt f (deriv f x) x := hdiff_at.hasDerivAt
        have hcont_at : ContDiffAt ℝ 1 f x :=
          (hcont.contDiffAt (isOpen_Ioo.mem_nhds hxioo))
        have hcont_at' : ContDiffAt ℝ 1 φ x := by simpa [hφ_coe] using hcont_at
        have htarget : f x ∈ φ.target := by
          have := φ.map_source hxsource
          simpa [hφ_coe] using this
        have hderiv_eq' :
            deriv f x = deriv φ x := by
          simp [hφ_coe]
        have hderiv_ne : deriv φ x ≠ 0 := by
          have hderiv_within_eq : derivWithin f (Set.Ioo a b) x = deriv f x :=
            derivWithin_of_isOpen isOpen_Ioo hxioo
          simpa [hderiv_eq', hderiv_within_eq] using hx_nonzero
        have hleft : φ.symm (f x) = x := by
          have := φ.left_inv hxsource
          simpa [hφ_coe] using this
        have hderiv_at_symm :
            HasDerivAt φ (deriv φ x) (φ.symm (f x)) := by
          have hderiv_target' : HasDerivAt φ (deriv φ x) x := by
            simpa [hφ_coe] using hderiv_target
          simpa [hleft] using hderiv_target'
        have hcont_at_symm : ContDiffAt ℝ 1 φ (φ.symm (f x)) := by
          simpa [hleft] using hcont_at'
        have hcont_symm :
            ContDiffAt ℝ 1 φ.symm (f x) :=
          φ.contDiffAt_symm_deriv hderiv_ne htarget hderiv_at_symm hcont_at_symm
        simpa [hφ_coe, derivWithin_of_isOpen isOpen_Ioo hxioo] using hcont_symm
      exact hcont_symm_on
    · intro y hy
      rcases hy with ⟨x, hxI, rfl⟩
      have hxsource : x ∈ φ.source := hxI.1
      have hxioo : x ∈ Set.Ioo a b := hxI.2.1
      have hleft : φ.symm (f x) = x := by
        have := φ.left_inv hxsource
        simpa [hφ_coe] using this
      have hderiv_fx : HasDerivAt φ (deriv φ x) x := by
        have hdiff_on : DifferentiableOn ℝ f (Set.Ioo a b) :=
          hcont.differentiableOn (by decide)
        have hdiff_within : DifferentiableWithinAt ℝ f (Set.Ioo a b) x :=
          hdiff_on x hxioo
        have hdiff_at : DifferentiableAt ℝ f x :=
          hdiff_within.differentiableAt (isOpen_Ioo.mem_nhds hxioo)
        have hderiv_f : HasDerivAt f (deriv f x) x := hdiff_at.hasDerivAt
        simpa [hφ_coe] using hderiv_f
      have hderiv_ne : deriv φ x ≠ 0 := by
        have hx_nonzero : derivWithin f (Set.Ioo a b) x ≠ 0 := hxI.2.2
        have hderiv_within_eq : derivWithin f (Set.Ioo a b) x = deriv f x :=
          derivWithin_of_isOpen isOpen_Ioo hxioo
        simpa [hφ_coe, hderiv_within_eq] using hx_nonzero
      have hy_target : f x ∈ φ.target := by
        have := φ.map_source hxsource
        simpa [hφ_coe] using this
      have hJ_eq' : φ.target ∩ φ.symm ⁻¹' I = J := by
        ext y
        constructor
        · intro hy
          set z := φ.symm y
          have hzI : z ∈ I := hy.2
          have hy' : f z = y := by
            have hy_target : y ∈ φ.target := hy.1
            have := φ.right_inv hy_target
            simpa [hφ_coe, z] using this
          exact ⟨z, hzI, hy'⟩
        · intro hy
          rcases hy with ⟨z, hzI, rfl⟩
          have hzsource : z ∈ φ.source := hzI.1
          have hztarget : f z ∈ φ.target := by
            have := φ.map_source hzsource
            simpa [hφ_coe] using this
          have hzleft : φ.symm (f z) = z := by
            have := φ.left_inv hzsource
            simpa [hφ_coe] using this
          have hz_nonzero : derivWithin f (Set.Ioo a b) (φ.symm (f z)) ≠ 0 := by
            have hz_nonzero' : derivWithin f (Set.Ioo a b) z ≠ 0 := hzI.2.2
            simpa [hzleft] using hz_nonzero'
          have hz_ioo : φ.symm (f z) ∈ Set.Ioo a b := by
            have hz_ioo' : z ∈ Set.Ioo a b := hzI.2.1
            simpa [hzleft] using hz_ioo'
          have hz_source : φ.symm (f z) ∈ φ.source := φ.map_target hztarget
          have hzI' : φ.symm (f z) ∈ I := ⟨hz_source, ⟨hz_ioo, hz_nonzero⟩⟩
          exact ⟨hztarget, by simpa [hφ_coe] using hzI'⟩
      have hpre' : IsOpen (φ.target ∩ φ.symm ⁻¹' I) :=
        (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hI_open)
      have hJ_open : IsOpen J := by
        simpa [hJ_eq', Set.inter_comm] using hpre'
      have hyJ : f x ∈ J := ⟨x, hxI, rfl⟩
      have hderiv_fx_symm :
          HasDerivAt φ (deriv φ x) (φ.symm (f x)) := by
        have hleft : φ.symm (f x) = x := by
          have := φ.left_inv hxsource
          simpa [hφ_coe] using this
        simpa [hleft] using hderiv_fx
      have hderiv_target :
          HasDerivAt φ.symm (deriv φ x)⁻¹ (f x) :=
        φ.hasDerivAt_symm (a := f x) (f' := deriv φ x) hy_target hderiv_ne hderiv_fx_symm
      have hderiv_J :
          HasDerivWithinAt φ.symm (deriv φ x)⁻¹ J (f x) :=
        hderiv_target.hasDerivWithinAt
      have hderiv_at_J :
          HasDerivAt φ.symm (deriv φ x)⁻¹ (f x) :=
        hderiv_J.hasDerivAt (hJ_open.mem_nhds hyJ)
      have hderiv_within_eq' :
          derivWithin φ.symm J (f x) = deriv φ.symm (f x) :=
        derivWithin_of_isOpen hJ_open hyJ
      have hderiv_at_eq :
          deriv φ.symm (f x) = (deriv φ x)⁻¹ := hderiv_at_J.deriv
      have hderiv_eq :
          derivWithin φ.symm J (f x) = (deriv φ x)⁻¹ :=
        by simpa [hderiv_within_eq'] using hderiv_at_eq
      have hderiv_within_eq :
          derivWithin f (Set.Ioo a b) x = deriv f x :=
        derivWithin_of_isOpen isOpen_Ioo hxioo
      calc
        derivWithin φ.symm J (f x) = (deriv φ x)⁻¹ := hderiv_eq
        _ = (deriv f x)⁻¹ := by simp [hφ_coe]
        _ = (derivWithin f (Set.Ioo a b) x)⁻¹ := by
              simp [hderiv_within_eq]
        _ = (derivWithin f (Set.Ioo a b) (φ.symm (f x)))⁻¹ := by
              simp [hleft]

