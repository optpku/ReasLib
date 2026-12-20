/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.RecessionFunction.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Analysis.Convex.LinearImage

/-!
# Convex closure under linear precomposition

Precomposing with a linear map between finite real coordinate spaces preserves
closed convexity and pulls back the effective domain. For a proper convex
function, if the range of the map meets the relative interior of the effective
domain, the relative interior also pulls back and convex closure commutes with
precomposition.

For a closed proper convex function finite at some point of the range, the
recession function commutes with the same precomposition.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

noncomputable section

/-- Precomposition with a linear map preserves closedness of convex functions. -/
lemma closedConvexFunction_precomp_linearMap {n m : Nat} {g : (Fin m → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    ERealFunction.ClosedConvexFunction g → ERealFunction.ClosedConvexFunction (fun x => g (A x)) := by
  intro hg
  have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin m → Real)) g := by
    simpa [ConvexFunction] using hg.1
  have hconv_on' :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) :=
    convexFunctionOn_precomp_linearMap (A := A) g hconv_on
  have hconv : ConvexFunction (fun x => g (A x)) := by
    simpa [ConvexFunction] using hconv_on'
  have hls : LowerSemicontinuous (fun x => g (A x)) :=
    hg.2.comp A.continuous_of_finiteDimensional
  exact ⟨hconv, hls⟩

/-- Effective domain of a precomposition is a preimage. -/
lemma effectiveDomain_precomp_linearMap {n m : Nat} {g : (Fin m → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) =
      A ⁻¹' effectiveDomain (Set.univ : Set (Fin m → Real)) g := by
  ext x
  simp [effectiveDomain_eq]

/-- For a proper convex function, the relative interior of the effective domain of its
linear precomposition is the preimage of the original relative interior in Euclidean coordinates,
provided the range of the map meets that relative interior. -/
lemma ri_effectiveDomain_preimage_linearMap
    {n m : Nat} {g : (Fin m → Real) → EReal}
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) g)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hri :
      ∃ x : Fin n → Real,
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm (A x) ∈
          euclideanRelativeInterior m
            (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm
              (effectiveDomain (Set.univ : Set (Fin m → Real)) g))) :
    let e_n := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let e_m := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m))
    let A_e : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m) :=
      (e_m.symm.toLinearMap).comp (A.comp e_n.toLinearMap)
    euclideanRelativeInterior n
        (Set.image e_n.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)))) =
      A_e ⁻¹' euclideanRelativeInterior m
        (Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g)) := by
  classical
  intro e_n e_m A_e
  have hconv_dom :
      Convex Real (effectiveDomain (Set.univ : Set (Fin m → Real)) g) :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin m → Real))) (f := g) hgproper.1
  have hconv_C :
      Convex Real
        (Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g)) := by
    simpa using hconv_dom.linear_image (e_m.symm.toLinearMap)
  have hri' :
      (A_e ⁻¹' euclideanRelativeInterior m
        (Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g))).Nonempty := by
    rcases hri with ⟨x, hx⟩
    refine ⟨e_n.symm x, ?_⟩
    simpa [A_e, e_n, e_m] using! hx
  have hpre :
      A_e ⁻¹' Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g) =
        Set.image e_n.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) := by
    have himage_m :
        Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g) =
          e_m ⁻¹' effectiveDomain (Set.univ : Set (Fin m → Real)) g := by
      simpa using
        (ContinuousLinearEquiv.image_eq_preimage_symm
          (e := e_m.symm)
          (s := effectiveDomain (Set.univ : Set (Fin m → Real)) g))
    have himage_n :
        Set.image e_n.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
          e_n ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) := by
      simpa using
        (ContinuousLinearEquiv.image_eq_preimage_symm
          (e := e_n.symm)
          (s := effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))))
    calc
      A_e ⁻¹' Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g) =
          A_e ⁻¹' (e_m ⁻¹' effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
            simp [himage_m]
      _ = (fun y => e_m (A_e y)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g := by
            simp [Set.preimage_preimage]
      _ = (fun y => A (e_n y)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g := by
            ext y
            simp [A_e, LinearMap.comp_apply]
      _ = e_n ⁻¹' (A ⁻¹' effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
            simp [Set.preimage_preimage]
      _ = e_n ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) := by
            simp [effectiveDomain_precomp_linearMap (A := A)]
      _ = Set.image e_n.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) := by
            simp [himage_n]
  have hri_eq :=
    (euclideanRelativeInterior_preimage_linearMap_eq_and_closure_preimage
      (n := n) (m := m) (A := A_e)
      (C := Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g))
      hconv_C hri').1
  simpa [hpre] using hri_eq

/-- Relative interior of the effective domain in preimage form under a linear map. -/
private lemma ri_effectiveDomain_preimage_linearMap_preimage
    {n m : Nat} {g : (Fin m → Real) → EReal}
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) g)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hri :
      ∃ x : Fin n → Real,
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm (A x) ∈
          euclideanRelativeInterior m
            (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm
              (effectiveDomain (Set.univ : Set (Fin m → Real)) g))) :
    let e_n := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let e_m := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m))
    let A_e : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m) :=
      (e_m.symm.toLinearMap).comp (A.comp e_n.toLinearMap)
    euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
      A_e ⁻¹' euclideanRelativeInterior m
        ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
  classical
  intro e_n e_m A_e
  have hri' :
      euclideanRelativeInterior n
          (Set.image e_n.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)))) =
        A_e ⁻¹' euclideanRelativeInterior m
          (Set.image e_m.symm (effectiveDomain (Set.univ : Set (Fin m → Real)) g)) := by
    simpa [e_n, e_m, A_e] using
      (ri_effectiveDomain_preimage_linearMap (hgproper := hgproper) (A := A) hri)
  have himage_n :
      Set.image e_n.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
        e_n ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) := by
    simpa using
      (ContinuousLinearEquiv.image_eq_preimage_symm
        (e := e_n.symm)
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))))
  have himage_m :
      Set.image e_m.symm
          (effectiveDomain (Set.univ : Set (Fin m → Real)) g) =
        e_m ⁻¹' effectiveDomain (Set.univ : Set (Fin m → Real)) g := by
    simpa using
      (ContinuousLinearEquiv.image_eq_preimage_symm
        (e := e_m.symm)
        (s := effectiveDomain (Set.univ : Set (Fin m → Real)) g))
  simpa [himage_n, himage_m] using! hri'

/-- Relative interior of the effective domain is preserved by convex closure. -/
private lemma ri_effectiveDomain_closure_eq {m : Nat} {g : (Fin m → Real) → EReal}
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) g) :
    euclideanRelativeInterior m
        ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) =
      euclideanRelativeInterior m
        ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
  simpa using
    (_root_.convexFunctionClosure_domain_spec
      (f := g) hgproper).2.2.2.1

/-- Convex closure commutes with linear precomposition of a proper convex function when
the range of the map meets the relative interior of the effective domain. -/
lemma convexFunctionClosure_precomp_linearMap_eq
    {n m : Nat} {g : (Fin m → Real) → EReal}
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) g)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hri :
      ∃ x : Fin n → Real,
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm (A x) ∈
          euclideanRelativeInterior m
            (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm
              (effectiveDomain (Set.univ : Set (Fin m → Real)) g))) :
    convexFunctionClosure (fun x => g (A x)) = fun x => convexFunctionClosure g (A x) := by
  classical
  let e_n := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let e_m := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m))
  let A_e : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m) :=
    (e_m.symm.toLinearMap).comp (A.comp e_n.toLinearMap)
  have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin m → Real)) g := hgproper.1
  have hconvA_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => g (A x)) :=
    convexFunctionOn_precomp_linearMap (A := A) g hconv_on
  have hconvA : ConvexFunction (fun x => g (A x)) := by
    simpa [ConvexFunction] using hconvA_on
  have hproper_cl :
      ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := g) hgproper).1.2
  have hconv_cl_on :
      ConvexFunctionOn (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g) :=
    hproper_cl.1
  have hconv_clA_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => convexFunctionClosure g (A x)) :=
    convexFunctionOn_precomp_linearMap (A := A) (convexFunctionClosure g) hconv_cl_on
  have hconv_clA : ConvexFunction (fun x => convexFunctionClosure g (A x)) := by
    simpa [ConvexFunction] using hconv_clA_on
  have hri_pre :
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
        A_e ⁻¹' euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
    simpa [e_n, e_m, A_e] using
      (ri_effectiveDomain_preimage_linearMap_preimage (hgproper := hgproper) (A := A) hri)
  have hri_cl :
      euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) =
        euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g) :=
    ri_effectiveDomain_closure_eq (hgproper := hgproper)
  have hri_closure :
      ∃ x : Fin n → Real,
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm (A x) ∈
          euclideanRelativeInterior m
            (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm
              (effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g))) := by
    rcases hri with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have himage_m :
        Set.image e_m.symm
            (effectiveDomain (Set.univ : Set (Fin m → Real)) g) =
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
      simpa [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using!
        (ContinuousLinearEquiv.image_eq_preimage_symm
          (e := e_m.symm)
          (s := effectiveDomain (Set.univ : Set (Fin m → Real)) g))
    have himage_m_cl :
        Set.image e_m.symm
            (effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) =
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) := by
      simpa [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using!
        (ContinuousLinearEquiv.image_eq_preimage_symm
          (e := e_m.symm)
          (s := effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)))
    have hx_pre :
        e_m.symm (A x) ∈
          euclideanRelativeInterior m
            ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
      have hx' :
          e_m.symm (A x) ∈
            euclideanRelativeInterior m
              (Set.image e_m.symm
                (effectiveDomain (Set.univ : Set (Fin m → Real)) g)) := by
        simpa using! hx
      simpa [himage_m] using hx'
    have hx_pre_cl :
        e_m.symm (A x) ∈
          euclideanRelativeInterior m
            ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) := by
      simpa [hri_cl] using hx_pre
    simpa [←himage_m_cl] using! hx_pre_cl
  have hri_pre_cl :
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real))
              (fun x => convexFunctionClosure g (A x))) =
        A_e ⁻¹' euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) := by
    simpa [e_n, e_m, A_e] using
      (ri_effectiveDomain_preimage_linearMap_preimage
        (hgproper := hproper_cl) (A := A) hri_closure)
  have hri_eq :
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real))
              (fun x => convexFunctionClosure g (A x))) := by
    calc
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))) =
          A_e ⁻¹' euclideanRelativeInterior m
            ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → Real)) g) := hri_pre
      _ = A_e ⁻¹' euclideanRelativeInterior m
            ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → Real)) (convexFunctionClosure g)) := by
            simpa using (congrArg (fun s => A_e ⁻¹' s) hri_cl.symm)
      _ = euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real))
                (fun x => convexFunctionClosure g (A x))) := by
            symm
            exact hri_pre_cl
  have hagree :
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => g (A x))),
        (fun x => g (A x)) x = (fun x => convexFunctionClosure g (A x)) x := by
    intro x hx
    have hx' :
        x ∈ A_e ⁻¹' euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
      simpa [hri_pre] using hx
    have hxA :
        A_e x ∈ euclideanRelativeInterior m
          ((fun x : EuclideanSpace Real (Fin m) => (x : Fin m → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → Real)) g) := by
      simpa [Set.mem_preimage] using hx'
    have hcl := convexFunctionClosure_eq_on_ri (f := g) hgproper (A_e x) hxA
    simpa [A_e, e_n, e_m] using! hcl.symm
  have hcl_eq :
      convexFunctionClosure (fun x => g (A x)) =
        convexFunctionClosure (fun x => convexFunctionClosure g (A x)) :=
    convexFunctionClosure_eq_of_agree_on_ri_effectiveDomain
      (n := n) (f := fun x => g (A x))
      (g := fun x => convexFunctionClosure g (A x))
      hconvA hconv_clA hri_eq hagree
  have hclosed_cl :
      ERealFunction.ClosedConvexFunction (convexFunctionClosure g) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := g) hgproper).1.1
  have hclosed_clA :
      ERealFunction.ClosedConvexFunction (fun x => convexFunctionClosure g (A x)) := by
    simpa using
      (closedConvexFunction_precomp_linearMap (A := A) (g := convexFunctionClosure g) hclosed_cl)
  have hbot_clA :
      ∀ x, (fun x => convexFunctionClosure g (A x)) x ≠ (⊥ : EReal) := by
    intro x
    have hbot := hproper_cl.2.2 (A x) (by simp)
    simpa using hbot
  have hclA :
      convexFunctionClosure (fun x => convexFunctionClosure g (A x)) =
        fun x => convexFunctionClosure g (A x) :=
    convexFunctionClosure_eq_of_closedConvexFunction (f := fun x => convexFunctionClosure g (A x))
      hclosed_clA hbot_clA
  calc
    convexFunctionClosure (fun x => g (A x)) =
        convexFunctionClosure (fun x => convexFunctionClosure g (A x)) := hcl_eq
    _ = fun x => convexFunctionClosure g (A x) := hclA

/-- For a proper convex function finite somewhere on the range of a linear map, a
closed function remains closed under precomposition and its recession function commutes with
precomposition. In the nonclosed case, convex closure commutes with precomposition when the
range meets the relative interior of the effective domain. -/
theorem linearMap_precomp_closed_recession_and_closure
    {n m : Nat} {g : (Fin m → Real) → EReal}
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) g)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hfinite : ∃ x : Fin n → Real, g (A x) ≠ (⊤ : EReal)) :
    let gA : (Fin n → Real) → EReal := fun x => g (A x)
    (ERealFunction.ClosedConvexFunction g →
        ERealFunction.ClosedConvexFunction gA ∧
          recessionFunctionEReal gA = fun y => recessionFunctionEReal g (A y)) ∧
      ((¬ ERealFunction.ClosedConvexFunction g) →
        (∃ x : Fin n → Real,
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm (A x) ∈
            euclideanRelativeInterior m
              (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).symm
                (effectiveDomain (Set.univ : Set (Fin m → Real)) g))) →
        convexFunctionClosure gA = fun x => convexFunctionClosure g (A x)) := by
  intro gA
  constructor
  · intro hclosed
    exact ⟨closedConvexFunction_precomp_linearMap A hclosed,
      recessionFunctionEReal_comp_linearMap hgproper hclosed A hfinite⟩
  · intro _hnotclosed hri
    exact convexFunctionClosure_precomp_linearMap_eq hgproper A hri
