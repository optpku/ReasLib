/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.TopExtension
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior

/-!
# Computing Fenchel conjugates on the relative interior

For an extended-real convex function on a finite real coordinate space,
the supremum defining its Fenchel conjugate can be taken over the relative
interior of its effective domain. The proof extends the restriction by
positive infinity and uses the fact that taking convex-function closure
leaves the conjugate unchanged.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

open scoped Matrix

/-- For a convex function `f` on `ℝ^n`, one can compute the Fenchel conjugate
`f*(x*) = sup_x (⟪x, x*⟫ - f x)` by restricting to points `x` in `ri (dom f)`. Here
`f* = ERealConvex.fenchelConjugate f`, `dom f = effectiveDomain Set.univ f`, and
`ri = intrinsicInterior ℝ`. -/
theorem fenchelConjugate_eq_sSup_intrinsicInterior_effectiveDomain (n : Nat)
    (f : (Fin n → Real) → EReal) (hf : ConvexFunction f) :
    ∀ xStar : Fin n → Real,
      ERealConvex.fenchelConjugate f xStar =
        sSup
          ((fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) ''
            intrinsicInterior ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) := by
  classical
  intro xStar
  -- Let `A := ri(dom f)` and extend `f` by `⊤` outside `A`.
  let C : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let A : Set (Fin n → Real) := intrinsicInterior ℝ C
  let g : (Fin n → Real) → EReal := fun x => if x ∈ A then f x else ⊤
  have hdomg : effectiveDomain (Set.univ : Set (Fin n → Real)) g = A :=
    effectiveDomain_if_eq_intrinsicInterior n f
  have hCconv : Convex ℝ C :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hf
  have hAconv : Convex ℝ A :=
    hCconv.intrinsicInterior
  have hg : ConvexFunction g := by
    simpa [g] using convexFunction_if_eq_top_on_compl (n := n) (f := f) hf (A := A) hAconv
  -- Transport between `EuclideanSpace` and `Fin n → ℝ` using the standard equivalence.
  let e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
    EuclideanSpace.equiv (ι := Fin n) (𝕜 := Real)
  let CE : Set (EuclideanSpace Real (Fin n)) := e ⁻¹' C
  let AE : Set (EuclideanSpace Real (Fin n)) := e ⁻¹' A
  have hriCE : euclideanRelativeInterior n CE = AE := by
    have hIE : intrinsicInterior ℝ CE = euclideanRelativeInterior n CE :=
      (euclideanRelativeInterior_eq_intrinsicInterior n CE).symm
    have hsymmC : e.symm '' C = CE := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [CE] using hy
      · intro hx
        refine ⟨e x, hx, ?_⟩
        simp
    have hsymmA : e.symm '' A = AE := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [AE] using hy
      · intro hx
        refine ⟨e x, hx, ?_⟩
        simp
    have hpre : intrinsicInterior ℝ CE = AE := by
      have himage :
          intrinsicInterior ℝ (e.symm '' C) = e.symm '' intrinsicInterior ℝ C :=
        ContinuousLinearEquiv.image_intrinsicInterior (e := e.symm) (s := C)
      -- Rewrite `intrinsicInterior C` as `A`.
      simpa [A, hsymmC, hsymmA] using himage
    calc
      euclideanRelativeInterior n CE = intrinsicInterior ℝ CE := by simpa using hIE.symm
      _ = AE := hpre
  have hriAE : euclideanRelativeInterior n AE = AE := by
    -- `AE = ri CE`, hence `ri AE = ri (ri CE) = ri CE = AE`.
    simpa [hriCE] using (euclidean_closure_closure_eq_and_relativeInterior_relativeInterior_eq n CE).2
  have hri :
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) =
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) g) := by
    have hri' : euclideanRelativeInterior n CE = euclideanRelativeInterior n AE := by
      -- Both sides are `AE`.
      simp [hriCE, hriAE]
    have hpre_f :
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) = CE := by
      ext x
      -- `EuclideanSpace.equiv` is `PiLp.ofLp`, which is also the coercion to functions.
      simp [CE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    have hpre_g :
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) g) = AE := by
      ext x
      simp [AE, e, hdomg, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    simpa [hpre_f, hpre_g] using hri'
  have hagree :
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C),
        f (x : Fin n → Real) = g (x : Fin n → Real) := by
    intro x hx
    have hxAE : x ∈ AE := by
      -- `ri CE = AE`.
      have : x ∈ euclideanRelativeInterior n CE := by simpa [CE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hx
      simpa [hriCE] using this
    have hxA : (x : Fin n → Real) ∈ A := by
      simpa [AE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hxAE
    simp [g, hxA]
  have hclosure : convexFunctionClosure f = convexFunctionClosure g := by
    refine
      (convexFunctionClosure_eq_of_agree_on_ri_effectiveDomain (n := n) (f := f) (g := g) hf hg
        (hri := hri) (hagree := hagree))
  have hconj : ERealConvex.fenchelConjugate f = ERealConvex.fenchelConjugate g := by
    calc
      ERealConvex.fenchelConjugate f = ERealConvex.fenchelConjugate (convexFunctionClosure f) := by
        simpa using (fenchelConjugate_eq_of_convexFunctionClosure (n := n) (f := f)).symm
      _ = ERealConvex.fenchelConjugate (convexFunctionClosure g) := by simp [hclosure]
      _ = ERealConvex.fenchelConjugate g := by
        simpa using (fenchelConjugate_eq_of_convexFunctionClosure (n := n) (f := g))
  have hgSup :
      ERealConvex.fenchelConjugate g xStar =
        sSup ((fun x : Fin n → Real => ((x ⬝ᵥ xStar : Real) : EReal) - f x) '' A) := by
    simpa [g] using (fenchelConjugate_if_eq_sSup_image (n := n) (f := f) (A := A) xStar)
  simp [hconj, hgSup, A, C]
