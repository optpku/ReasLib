/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Differentiability
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Continuous differentiability of convex functions on open sets

A real-valued convex function on an open convex subset of `Fin n → ℝ` is continuously
differentiable there if it is differentiable at every point of the set.

On a nonempty open convex set, extending the function by `+∞` gives a proper convex
function whose effective-domain interior is the original set. At differentiability points
in the set, the two coordinate gradients agree. Continuity of the gradient of the extension
then gives continuity of the within Fréchet derivative of the original function.
-/

open scoped Topology
open ERealFunction hiding effectiveDomain

@[expose] public section

/-- The `+∞` extension of a real-valued convex function on a nonempty
open convex set is proper convex on all of `ℝⁿ`, and its effective-domain interior is exactly the
original open set. -/
lemma ConvexOn.properConvex_add_extendedIndicator
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) (_hCconv : Convex ℝ C) (hCne : C.Nonempty) (hf : ConvexOn ℝ C f) :
    let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator C x
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fExt ∧
      interior (effectiveDomain (Set.univ : Set (Fin n → Real)) fExt) = C := by
  classical
  intro fExt
  have hEq :
      fExt = fun x : Fin n → Real => if x ∈ C then (f x : EReal) else (⊤ : EReal) := by
    -- Rewrite the extension into the standard "finite on `C`, `⊤` off `C`" form.
    funext x
    by_cases hx : x ∈ C <;> simp [fExt, hx]
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fExt := by
    -- Convexity is exactly the textbook extension-by-`⊤` construction.
    rw [hEq]
    simpa using (convexFunctionOn_univ_if_top (C := C) (g := f) hf)
  rcases hCne with ⟨x0, hx0⟩
  have hnonempty :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) fExt) := by
    refine ⟨(x0, f x0), ?_⟩
    -- A point of `C` gives a finite epigraph point for the extension.
    exact (mem_epigraph_univ_iff (f := fExt)).2 (by simp [fExt, hx0])
  have hnotBot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), fExt x ≠ (⊥ : EReal) := by
    intro x _hx
    -- The extension is finite on `C` and `⊤` off `C`, so it never hits `⊥`.
    by_cases hx : x ∈ C
    · simp [fExt, hx]
    · simp [fExt, hx]
  have hDom :
      effectiveDomain (Set.univ : Set (Fin n → Real)) fExt = C := by
    -- Finite-valued points of the extension are exactly the points of `C`.
    ext x
    rw [effectiveDomain_eq]
    by_cases hx : x ∈ C
    · simp [fExt, hx]
    · simp [fExt, hx]
  refine ⟨⟨hconv, hnonempty, hnotBot⟩, ?_⟩
  -- Taking interiors now recovers the original open set.
  simpa [hDom] using hCopen.interior_eq

/-- The dot-product functional depends continuously on its coefficient vector. -/
private theorem continuous_dotProductStrongDual {n : ℕ} :
    Continuous (dotProductStrongDual (ι := Fin n)) := by
  let L : (Fin n → Real) →ₗ[ℝ] ((Fin n → Real) →L[ℝ] Real) :=
    { toFun := dotProductStrongDual
      map_add' := by
        intro v w
        ext y
        -- Evaluate both continuous linear maps on an arbitrary test vector.
        simp [dotProductStrongDual_apply, add_dotProduct]
      map_smul' := by
        intro a v
        ext y
        -- Scalar multiplication distributes through the dot product in the first argument.
        simp [dotProductStrongDual_apply, smul_dotProduct] }
  -- Finite-dimensional linear maps are automatically continuous.
  simpa [L] using L.continuous_of_finiteDimensional

/-- On an open set, the within derivative at a differentiability point is the
dot-product functional of the coordinate gradient. -/
private theorem fderivWithin_eq_dotProductStrongDual
    {n : ℕ} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hCopen : IsOpen C) (hdiff : DifferentiableOn ℝ f C) :
    ∀ x ∈ C, fderivWithin ℝ f C x = dotProductStrongDual (euclideanGradientAt f x) := by
  intro x hx
  rw [fderivWithin_of_isOpen hCopen hx]
  exact (hasFDerivAt_dotProductStrongDual_euclideanGradientAt
    ((hdiff x hx).differentiableAt (hCopen.mem_nhds hx))).fderiv

/-- Once the Euclidean gradient is known to be continuous on `C`,
the usual `ContDiffOn ℝ 1` criterion on an open set applies. -/
private lemma contDiffOn_one_of_continuous_coordinateGradient
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) (hdiff : DifferentiableOn ℝ f C)
    (hgrad : ContinuousOn (fun x => euclideanGradientAt f x) C) :
    ContDiffOn ℝ 1 f C :=
  by
  have hDerivativeCont :
      ContinuousOn
        (fun x =>
          dotProductStrongDual (euclideanGradientAt f x))
        C :=
    -- Compose the continuous gradient field with the continuous dot-product parametrization.
    (continuous_dotProductStrongDual
      (n := n)).comp_continuousOn' hgrad
  have hFDerivCont :
      ContinuousOn (fderivWithin ℝ f C) C := by
    -- Replace the within-derivative by the already identified dot-product formula.
    refine hDerivativeCont.congr ?_
    intro x hx
    simpa using
      fderivWithin_eq_dotProductStrongDual
        (hCopen := hCopen) (hdiff := hdiff) x hx
  -- The open-set `C¹` criterion reduces the goal to continuity of `fderivWithin`.
  simpa using
    ((contDiffOn_succ_iff_fderivWithin (hs := hCopen.uniqueDiffOn) (n := 0) (f := f)
      (s := C)).2 <|
      by
        refine ⟨hdiff, ?_, ?_⟩
        · intro hzero
          exfalso
          simp at hzero
        · simpa [contDiffOn_zero] using hFDerivCont)

/-- At an interior point where the real function is differentiable, extending it
by positive infinity off the open set preserves its coordinate gradient witness. -/
private theorem add_extendedIndicator_hasCoordinateGradientAt
    {n : ℕ} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hCopen : IsOpen C) {x : Fin n → ℝ} (hx : x ∈ C)
    (hdiffAt : DifferentiableAt ℝ f x) :
    let fExt : (Fin n → ℝ) → EReal := fun y => (f y : EReal) + extendedIndicator C y
    HasCoordinateGradientAt fExt x (euclideanGradientAt f x) ∧
      (∀ᶠ z in 𝓝[≠] x, z ∈ _root_.effectiveDomain Set.univ fExt ∧ fExt z ≠ ⊥) := by
  intro fExt
  have hval (z : Fin n → ℝ) (hz : z ∈ C) : fExt z = (f z : EReal) := by
    simp [fExt, hz]
  have hC : C ∈ 𝓝 x := hCopen.mem_nhds hx
  have hfinite : ∀ᶠ z in 𝓝 x, z ∈ finite_domain fExt := by
    filter_upwards [hC] with z hz
    simp [hval z hz]
  have hInt := mem_interior_iff_mem_nhds.mpr hfinite
  have hnear : ∀ᶠ z in 𝓝[≠] x, z ∈ _root_.effectiveDomain Set.univ fExt ∧ fExt z ≠ ⊥ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hC] with z hz
    simp [effectiveDomain_eq, hval z hz]
  have hfilter : nhdsWithin x ({z | z ≠ x} ∩ _root_.effectiveDomain Set.univ fExt) = 𝓝[≠] x :=
    nhdsWithin_inter_of_mem' (hnear.mono fun _ hz => hz.1)
  have heq : f =ᶠ[𝓝 x] fun z => (fExt z).toReal := by
    filter_upwards [hC] with z hz
    simp [hval z hz]
  have hd := (hasFDerivAt_dotProductStrongDual_euclideanGradientAt hdiffAt).congr_of_eventuallyEq heq.symm
  refine ⟨⟨by simp [hval x hx], by simp [hval x hx], ?_⟩, hnear⟩
  have hrem := (hasFDerivAt_toReal_iff_tendsto_ereal_remainder hInt _).mp hd
  have hq : coordinateGradientErrorQuotient fExt x (euclideanGradientAt f x) =
      fun y => ((fExt y - fExt x).toReal - euclideanGradientAt f x ⬝ᵥ (y - x)) / ‖y - x‖ := rfl
  simpa only [hq, dotProductStrongDual_apply, hfilter] using hrem

/-- The local `EReal` differentiability witness for the extension has
the same gradient as the original real-valued function. -/
theorem ERealFunction.add_extendedIndicator_differentiableAt_and_gradient_eq
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) {x : Fin n → Real} (hx : x ∈ C)
    (hdiffAt : DifferentiableAt ℝ f x) :
    let fExt : (Fin n → Real) → EReal := fun y => (f y : EReal) + extendedIndicator C y
    ∃ hExt : CoordinateDifferentiableAt fExt x, coordinateGradientAt hExt = euclideanGradientAt f x := by
  intro fExt
  rcases add_extendedIndicator_hasCoordinateGradientAt
      (hCopen := hCopen) (f := f) (x := x) hx hdiffAt with
    ⟨hHasGrad, hFinite⟩
  let hExt : CoordinateDifferentiableAt fExt x := ⟨euclideanGradientAt f x, hHasGrad, hFinite⟩
  refine ⟨hExt, ?_⟩
  exact (coordinateGradientAt_eq_euclideanGradientAt hExt).trans
    (hHasGrad.eq_euclideanGradientAt hFinite).symm

/-- The differentiability set of the `+∞` extension inside its
effective-domain interior is exactly the original open set `C`. -/
private lemma differentiabilitySet_add_extendedIndicator_eq
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hdiff : DifferentiableOn ℝ f C) (hCne : C.Nonempty) :
    let fExt : (Fin n → Real) → EReal := fun y => (f y : EReal) + extendedIndicator C y
    let U : Set (Fin n → Real) :=
      interior (effectiveDomain (Set.univ : Set (Fin n → Real)) fExt)
    let D : Set (Fin n → Real) := {x | x ∈ U ∧ CoordinateDifferentiableAt fExt x}
    D = C := by
  intro fExt U D
  obtain ⟨_, hInterior⟩ :=
    ConvexOn.properConvex_add_extendedIndicator
      (hCopen := hCopen) (_hCconv := hCconv) hCne hf
  ext x
  constructor
  · intro hxD
    -- Differentiability for the extension is only recorded on the effective-domain interior.
    exact hInterior ▸ hxD.1
  · intro hxC
    have hdiffAt : DifferentiableAt ℝ f x :=
      (hdiff x hxC).differentiableAt (hCopen.mem_nhds hxC)
    rcases ERealFunction.add_extendedIndicator_differentiableAt_and_gradient_eq
        (hCopen := hCopen) (f := f) (x := x) hxC hdiffAt with
      ⟨hExt, _⟩
    -- Every point of `C` yields an extension differentiability witness, so it lies in `D`.
    have hxU : x ∈ U := by
      change x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) fExt)
      exact hInterior.symm ▸ hxC
    exact ⟨hxU, hExt⟩

/-- A convex real function that is differentiable on an open convex set has a
continuous coordinate gradient there. -/
private lemma continuousOn_coordinateGradient_of_convex
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hdiff : DifferentiableOn ℝ f C) :
    ContinuousOn (fun x => euclideanGradientAt f x) C :=
  by
  classical
  by_cases hCempty : C = ∅
  · simp [hCempty]
  · have hCne : C.Nonempty := by
      by_contra hCnone
      exact hCempty (Set.eq_empty_iff_forall_notMem.mpr (by
        intro x hx
        exact hCnone ⟨x, hx⟩))
    let fExt : (Fin n → Real) → EReal := fun y => (f y : EReal) + extendedIndicator C y
    obtain ⟨hproper, hInterior⟩ :=
      ConvexOn.properConvex_add_extendedIndicator
        (hCopen := hCopen) (_hCconv := hCconv) hCne hf
    let U : Set (Fin n → Real) :=
      interior (effectiveDomain (Set.univ : Set (Fin n → Real)) fExt)
    let D : Set (Fin n → Real) := {x | x ∈ U ∧ CoordinateDifferentiableAt fExt x}
    have hD_eq_C : D = C := by
      simpa [U, D] using
        differentiabilitySet_add_extendedIndicator_eq
          (hCopen := hCopen) (hCconv := hCconv) (hf := hf) (hdiff := hdiff) hCne
    rw [continuousOn_iff_continuous_domRestrict]
    let toD : {x // x ∈ C} → {x // x ∈ D} :=
      fun x => ⟨x.1, hD_eq_C.symm ▸ x.2⟩
    have hToDContinuous : Continuous toD :=
      (Homeomorph.setCongr hD_eq_C.symm).continuous_toFun
    have hGradContD : Continuous (fun x : D => coordinateGradientAt x.2.2) :=
      ERealFunction.continuous_gradient_on_differentiabilitySet fExt hproper
    have hGradContC :
        Continuous (fun x : {x // x ∈ C} => coordinateGradientAt (toD x).2.2) :=
      hGradContD.comp hToDContinuous
    have hGradEq :
        (fun x : {x // x ∈ C} => coordinateGradientAt (toD x).2.2) =
          fun x : {x // x ∈ C} => euclideanGradientAt f x.1 := by
      funext x
      have hdiffAt : DifferentiableAt ℝ f x.1 :=
        (hdiff x.1 x.2).differentiableAt (hCopen.mem_nhds x.2)
      rcases ERealFunction.add_extendedIndicator_differentiableAt_and_gradient_eq
          (hCopen := hCopen) (f := f) (x := x.1) x.2 hdiffAt with
        ⟨hExt, hExtGrad⟩
      exact hExtGrad
    change Continuous (fun x : {x // x ∈ C} => euclideanGradientAt f x.1)
    rw [← hGradEq]
    exact hGradContC

/-- A finite convex function on an open convex set `C` that is differentiable
on all of `C` is continuously differentiable on `C`. -/
theorem ConvexOn.contDiffOn_one_of_differentiableOn_open
    {n : Nat} {C : Set (Fin n → Real)} {f : (Fin n → Real) → Real}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hdiff : DifferentiableOn ℝ f C) :
    ContDiffOn ℝ 1 f C := by
  by_cases hCempty : C = ∅
  · -- The empty-set case is immediate.
    simp [hCempty]
  · have hgrad :
        ContinuousOn (fun x => euclideanGradientAt f x) C :=
        continuousOn_coordinateGradient_of_convex hCopen hCconv hf hdiff
    -- Once gradient continuity is available, the open-set `C¹` criterion is routine.
    exact
      contDiffOn_one_of_continuous_coordinateGradient
        hCopen hdiff hgrad
