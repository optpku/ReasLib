/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Orthant
public import ReasLib.Analysis.Convex.SimplexSemicontinuity
public import ReasLib.Analysis.Convex.TopExtension
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
-/

/-!
# Continuous extensions of convex functions

A finite convex function on the relative interior of a locally simplicial
convex set extends to a finite continuous convex function on the whole set
if it is bounded above on every bounded subset of the relative interior.
The extension is unique on the set. For a coordinatewise nondecreasing
convex function on the positive orthant, monotonicity supplies the upper
bounds and gives a unique continuous convex extension to the nonnegative
orthant.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

public section

/-- Let `C` be a locally simplicial convex set, and let `f` be a finite convex
function on `ri C` which is bounded above on every bounded subset of `ri C`. Then `f` can be
extended in one and only one way to a continuous finite convex function on the whole of `C`. -/
theorem ConvexOn.exists_unique_extension_of_locallySimplicial {n : ℕ}
    {C : Set (Fin n → Real)} (hCconv : Convex ℝ C) (hCloc : Set.LocallySimplicial n C)
    (f : EuclideanSpace Real (Fin n) → Real)
    (hfconv :
      ConvexOn ℝ
        (euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C))
        f)
    (hf_bddAbove :
      ∀ s,
        s ⊆
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) →
          Bornology.IsBounded s → BddAbove (f '' s)) :
    ∃ g : EuclideanSpace Real (Fin n) → Real,
      (ConvexOn ℝ ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) g ∧
          ContinuousOn g
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) ∧
        (∀ x ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C),
          g x = f x)) ∧
        ∀ g' : EuclideanSpace Real (Fin n) → Real,
          (ConvexOn ℝ ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) g' ∧
              ContinuousOn g'
                ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C) ∧
            (∀ x ∈
                euclideanRelativeInterior n
                  ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C),
              g' x = f x)) →
            ∀ x ∈ ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C),
              g' x = g x := by
  classical
  by_cases hCempty : C = ∅
  · subst hCempty
    refine ⟨(fun _ => 0), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨convex_empty, ?_⟩
        intro x hx y hy a b ha hb hab
        exact (hx.elim)
      · simp
      · intro x hx
        have hx' : x ∈ (∅ : Set (EuclideanSpace Real (Fin n))) :=
          (euclideanRelativeInterior_subset_closure n (∅ : Set (EuclideanSpace Real (Fin n)))).1 hx
        exact hx'.elim
    · intro g' hg' x hx
      simp at hx
  · have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.2 hCempty
    -- Set up the ambient Euclidean set and its relative interior.
    set CE : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C
    set riCE : Set (EuclideanSpace Real (Fin n)) := euclideanRelativeInterior n CE
    let e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
    -- Extend `f` by `⊤` outside `riCE`, and form the convex closure.
    let F : (Fin n → Real) → EReal :=
      fun x : Fin n → Real => if e.symm x ∈ riCE then (f (e.symm x) : EReal) else (⊤ : EReal)
    let clF : (Fin n → Real) → EReal := convexFunctionClosure F
    -- `riCE` is nonempty because `CE` is a nonempty convex set.
    let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) := e.toLinearMap
    have hCEconv : Convex ℝ CE := by
      have hCE' : CE = A ⁻¹' C := by
        ext x
        simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      simpa [hCE'] using hCconv.linear_preimage A
    have hCEne : CE.Nonempty := by
      rcases hCne with ⟨y, hyC⟩
      refine ⟨e.symm y, ?_⟩
      -- show the coercion of `e.symm y` lies in `C`
      simpa [CE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hyC
    have hriCEne : riCE.Nonempty := by
      have h := (euclideanRelativeInterior_closure_convex_affineSpan (n := n) (C := CE) hCEconv)
      exact h.2.2.2.2 hCEne
    have hFproper :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) F := by
      simpa [F] using
        (properConvexFunctionOn_univ_if_top_comp_symm (n := n) (riCE := riCE)
          hriCEne f hfconv e)
    have hcl_props :=
      convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := F) hFproper
    have hcl_closed : ERealFunction.ClosedConvexFunction clF := by
      simpa [clF] using hcl_props.1.1
    have hcl_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) clF := by
      simpa [clF] using hcl_props.1.2
    have hagree :=
      (by
        intro x hx
        simpa [clF] using hcl_props.2 x hx :
        ∀ x ∈
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real)) F),
          clF x = F x)
    have hdomF :
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) F = riCE) ∧
          euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) F) = riCE := by
      simpa [CE, riCE, e, F] using
        (preimage_effectiveDomain_if_top_relativeInterior (n := n) (C := C) f)
    -- Finiteness of `clF` on `C` from boundedness on bounded subsets of `riCE`.
    have hCsub : C ⊆ effectiveDomain (Set.univ : Set (Fin n → Real)) clF := by
      intro y hyC
      have hyclosure : (e.symm y : EuclideanSpace Real (Fin n)) ∈ closure riCE := by
        have hcl_eq :
            closure riCE = closure CE :=
          (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq (n := n)
              (C := CE) hCEconv).1
        have hyCE : (e.symm y : EuclideanSpace Real (Fin n)) ∈ CE := by
          simpa [CE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hyC
        have : (e.symm y : EuclideanSpace Real (Fin n)) ∈ closure CE := subset_closure hyCE
        simpa [hcl_eq] using this
      have hneTop :
          clF y ≠ (⊤ : EReal) := by
        simpa [clF, F] using
          (convexFunctionClosure_ne_top_of_bddAbove_on_bounded
            (n := n) (riCE := riCE) (f := f) (hf_bddAbove := hf_bddAbove) (e := e) y hyclosure)
      have hltTop : clF y < (⊤ : EReal) := (lt_top_iff_ne_top).2 hneTop
      have :
          y ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ clF x < (⊤ : EReal)} := by
        exact ⟨by simp, hltTop⟩
      simpa [effectiveDomain_eq] using this
    -- Local simpliciality gives continuity of `clF` on `C`.
    have hcont_clF_C : ContinuousOn clF C := by
      have hcont :=
        (ConvexFunctionOn.upperSemicontinuousOn_of_locallySimplicial (n := n) (f := clF)
            (hf := hcl_proper.1) (hS := hCloc) (hSdom := hCsub)).2
      exact hcont hcl_closed
    -- Define the real-valued extension on `CE` by `toReal`.
    let g : EuclideanSpace Real (Fin n) → Real := fun x => (clF (x : Fin n → Real)).toReal
    have hg_cont : ContinuousOn g CE := by
      -- `clF` is continuous on `C`, hence `clF ∘ A` is continuous on `CE = A ⁻¹' C`.
      have hCE' : CE = A ⁻¹' C := by
        ext x
        simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      have hcont_clF_A :
          ContinuousOn (fun x : EuclideanSpace Real (Fin n) => clF (A x)) CE := by
        refine hcont_clF_C.comp (A.continuous_of_finiteDimensional.continuousOn) ?_
        intro x hx
        simpa [hCE'] using hx
      have hmaps :
          Set.MapsTo (fun x : EuclideanSpace Real (Fin n) => clF (A x)) CE
            ({⊥, ⊤}ᶜ : Set EReal) :=
        by
          intro x hx
          have hxC : A x ∈ C := by
            simpa [hCE'] using hx
          have hneTop : clF (A x) ≠ (⊤ : EReal) :=
            mem_effectiveDomain_imp_ne_top (S := Set.univ) (f := clF) (hCsub hxC)
          have hneBot : clF (A x) ≠ (⊥ : EReal) := hcl_proper.2.2 (A x) (by simp)
          exact by
            simp [Set.mem_compl_iff, Set.mem_insert_iff, hneBot, hneTop]
      have hcont_gA :
          ContinuousOn (fun x : EuclideanSpace Real (Fin n) => (clF (A x)).toReal) CE :=
        (EReal.continuousOn_toReal).comp hcont_clF_A hmaps
      -- Rewrite `(clF (A x)).toReal` as `g x`.
      have hrewrite :
          (fun x : EuclideanSpace Real (Fin n) => (clF (A x)).toReal) = g := by
        funext x
        simp [g, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      simpa only [hrewrite] using hcont_gA
    have hg_conv : ConvexOn ℝ CE g := by
      -- Convexity of `toReal ∘ clF` on `effectiveDomain clF`.
      have hconv_dom :
          ConvexOn ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) clF)
            (fun x => (clF x).toReal) := by
        have hconv := (convexFunctionOn_univ_iff_is_convex_function clF).mp hcl_proper.1
        have hfinite := convexOn_toReal_of_is_convex_function hconv
          (fun x _ => hcl_proper.2.2 x (Set.mem_univ x))
        simpa [effectiveDomain_eq, effective_domain] using hfinite
      have hconv_C : ConvexOn ℝ C (fun x => (clF x).toReal) :=
        hconv_dom.subset hCsub hCconv
      have hCE' : CE = A ⁻¹' C := by
        ext x
        simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      have hconv_CE' :
          ConvexOn ℝ (A ⁻¹' C) ((fun x => (clF x).toReal) ∘ A) :=
        (ConvexOn.comp_linearMap (hf := hconv_C) A)
      -- Rewrite in terms of the coercion preimage `CE` and `g`.
      rw [hCE']
      exact hconv_CE'
    have hg_eq : ∀ x ∈ riCE, g x = f x := by
      intro x hxri
      have hx' :
          x ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) F) := by
        simpa [hdomF.2] using hxri
      have hcl_eq : clF x = F x := hagree x hx'
      have hsymm : e.symm (x : Fin n → Real) = x := by
        have hx_eq : (x : Fin n → Real) = e x := by
          simp [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
        simp [hx_eq]
      have hFx : F (x : Fin n → Real) = (f x : EReal) := by
        simp [F, hsymm, hxri]
      -- Convert the EReal equality to a real one via `toReal`.
      simp [g, hcl_eq, hFx]
    -- Uniqueness on `CE` from density of `riCE`.
    have hri_sub : riCE ⊆ CE := (euclideanRelativeInterior_subset_closure n CE).1
    have hCEclosure : CE ⊆ closure riCE := by
      have hcl_eq :
          closure riCE = closure CE :=
        (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq (n := n)
            (C := CE) hCEconv).1
      intro x hx
      have : x ∈ closure CE := subset_closure hx
      simpa [hcl_eq] using this
    refine ⟨g, ?_, ?_⟩
    · refine ⟨hg_conv, hg_cont, ?_⟩
      intro x hxri
      simpa [riCE] using hg_eq x hxri
    · intro g' hg'
      have hagree_ri : Set.EqOn g' g riCE :=
        fun x hx => (hg'.2.2 x hx).trans (hg_eq x hx).symm
      exact hagree_ri.of_subset_closure hg'.2.1 hg_cont hri_sub hCEclosure

/-- Let `C ⊆ ℝ^n` be the nonnegative orthant,
`C = {x = (ξ₁, …, ξₙ) | ξⱼ ≥ 0, j = 1, …, n}`. Assume `f` is a finite convex function on the
positive orthant `int C` and is non-decreasing in each coordinate.

Then `f` is bounded above on every bounded subset of the positive orthant, and hence `f` admits a
unique extension to a finite continuous convex function on the whole nonnegative orthant `C`. -/
theorem ConvexOn.nonnegativeOrthant_extension_of_monotoneOn {n : ℕ}
    (f : (Fin n → Real) → Real)
    (hfconv : ConvexOn ℝ {x : Fin n → Real | ∀ i, 0 < x i} f)
    (hfmono : MonotoneOn f {x : Fin n → Real | ∀ i, 0 < x i}) :
    (∀ s,
        s ⊆ {x : Fin n → Real | ∀ i, 0 < x i} →
          Bornology.IsBounded s → BddAbove (f '' s)) ∧
      (∃ g : (Fin n → Real) → Real,
          (ConvexOn ℝ {x : Fin n → Real | ∀ i, 0 ≤ x i} g ∧
              ContinuousOn g {x : Fin n → Real | ∀ i, 0 ≤ x i} ∧
            (∀ x ∈ {x : Fin n → Real | ∀ i, 0 < x i}, g x = f x)) ∧
            ∀ g' : (Fin n → Real) → Real,
              (ConvexOn ℝ {x : Fin n → Real | ∀ i, 0 ≤ x i} g' ∧
                  ContinuousOn g' {x : Fin n → Real | ∀ i, 0 ≤ x i} ∧
                (∀ x ∈ {x : Fin n → Real | ∀ i, 0 < x i}, g' x = f x)) →
                ∀ x ∈ {x : Fin n → Real | ∀ i, 0 ≤ x i}, g' x = g x) := by
  classical
  -- Part (1): boundedness above on bounded subsets of the positive orthant.
  have hbdd :
      ∀ s,
        s ⊆ {x : Fin n → Real | ∀ i, 0 < x i} →
          Bornology.IsBounded s → BddAbove (f '' s) := by
    intro s hs hsbdd
    have hpos : (positiveOrthant n) = {x : Fin n → Real | ∀ i, 0 < x i} :=
      Set.ext fun _ => mem_positiveOrthant_iff n
    rw [← hpos] at hfmono hs
    exact hfmono.bddAbove_image_positiveOrthant hs hsbdd
  refine ⟨hbdd, ?_⟩
  -- Extend from the positive orthant to the nonnegative orthant.
  let C : Set (Fin n → Real) := {x : Fin n → Real | ∀ i, 0 ≤ x i}
  let pos : Set (Fin n → Real) := {x : Fin n → Real | ∀ i, 0 < x i}
  have hCconv : Convex ℝ C := by
    -- Coordinatewise `Ici` is convex, hence their product is convex.
    have hC :
        C = (Set.univ : Set (Fin n)).pi (fun _ : Fin n => Set.Ici (0 : Real)) := by
      ext x
      simp [C, Set.pi]
    simpa [hC] using
      (convex_pi (s := (Set.univ : Set (Fin n))) (t := fun _ : Fin n => Set.Ici (0 : Real))
        (by intro _ _; exact convex_Ici (0 : Real)))
  have hCloc : Set.LocallySimplicial n C := by
    exact Set.locallySimplicial_nonnegativeOrthant (n := n)
  -- Form the Euclidean preimage of the nonnegative orthant.
  set CE : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C
  have hriCE :
      euclideanRelativeInterior n CE =
        {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
    rw [euclideanRelativeInterior_eq_intrinsicInterior]
    simpa [C, CE] using (intrinsicInterior_preimage_nonnegativeOrthant (n := n))
  let fE : EuclideanSpace Real (Fin n) → Real := fun x => f (x : Fin n → Real)
  -- Transport convexity from `pos` to `euclideanRelativeInterior n CE`.
  let e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
  let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) := e.toLinearMap
  have hpre_pos :
      {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} = A ⁻¹' pos := by
    ext x
    simp [pos, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
  have hfconvE :
      ConvexOn ℝ (euclideanRelativeInterior n CE) fE := by
    have hfconvA :
        ConvexOn ℝ (A ⁻¹' pos) (fun x : EuclideanSpace Real (Fin n) => f (A x)) :=
      (ConvexOn.comp_linearMap (hf := hfconv) A)
    rw [hriCE, hpre_pos]
    exact hfconvA
  -- Boundedness above for `fE` on bounded subsets of `euclideanRelativeInterior n CE`.
  have hf_bddAboveE :
      ∀ s,
        s ⊆ euclideanRelativeInterior n CE →
          Bornology.IsBounded s → BddAbove (fE '' s) := by
    intro s hsri hsbdd
    have hspos :
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' s ⊆ pos := by
      rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
        have : x ∈ euclideanRelativeInterior n CE := hsri hx
        simpa [hriCE] using this
      simpa [pos] using hx'
    have hsbdd' :
        Bornology.IsBounded
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' s) := by
      have hEq :
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) =
            fun x => e x := by
        funext x
        simp [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      rw [hEq]
      exact e.lipschitzWith.isBounded_image hsbdd
    have : BddAbove (f '' ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' s)) :=
      hbdd _ hspos hsbdd'
    simpa [fE, Set.image_image] using this
  -- Extend the transported function on the Euclidean preimage.
  rcases
      ConvexOn.exists_unique_extension_of_locallySimplicial
        (n := n) (C := C) (hCconv := hCconv) (hCloc := hCloc) (f := fE) hfconvE hf_bddAboveE with
    ⟨gE, ⟨hgEconv, hgEcont, hgEeq⟩, hgEuniq⟩
  -- Pull back the `EuclideanSpace` extension to `(Fin n → Real)` using the linear equivalence.
  let g : (Fin n → Real) → Real := fun x => gE (e.symm x)
  refine ⟨g, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · -- Convexity of `g` on `C`.
      have hCE : CE = A ⁻¹' C := by
        ext x
        simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      have hpreC : e.symm.toLinearMap ⁻¹' CE = C := by
        ext x
        simp [hCE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      have hg_conv' : ConvexOn ℝ (e.symm.toLinearMap ⁻¹' CE) (gE ∘ e.symm.toLinearMap) :=
        (ConvexOn.comp_linearMap (hf := hgEconv) e.symm.toLinearMap)
      rw [hpreC] at hg_conv'
      exact hg_conv'
    · -- Continuity of `g` on `C`.
      have hCE : CE = A ⁻¹' C := by
        ext x
        simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
      have hmaps : Set.MapsTo e.symm C CE := by
        intro x hx
        have : e.symm x ∈ A ⁻¹' C := by
          simpa [A] using hx
        simpa [hCE] using this
      have hcomp :
          ContinuousOn (fun x : Fin n → Real => gE (e.symm x)) C :=
        hgEcont.comp e.symm.continuous.continuousOn hmaps
      simpa [g] using hcomp
    · -- Agreement with `f` on the positive orthant.
      intro x hx
      have hxE : e.symm x ∈ euclideanRelativeInterior n CE := by
        have : e.symm x ∈ {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
          intro i
          simpa [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using (hx i)
        simpa [hriCE] using this
      have := hgEeq (e.symm x) hxE
      simpa [g, fE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using this
  · -- Uniqueness of the pulled-back extension.
    intro g' hg'
    -- Push `g'` forward to `EuclideanSpace` and use uniqueness there.
    let gE' : EuclideanSpace Real (Fin n) → Real := fun x => g' (e x)
    have hCE : CE = A ⁻¹' C := by
      ext x
      simp [CE, A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    have hgE'conv : ConvexOn ℝ CE gE' := by
      have : ConvexOn ℝ (A ⁻¹' C) (fun x : EuclideanSpace Real (Fin n) => g' (A x)) :=
        (ConvexOn.comp_linearMap (hf := hg'.1) A)
      rw [hCE]
      exact this
    have hgE'cont : ContinuousOn gE' CE := by
      have hg'cont : ContinuousOn g' C := hg'.2.1
      have hmaps : Set.MapsTo e CE C := by
        intro x hx
        have hxC : A x ∈ C := by
          simpa [hCE, A] using hx
        simpa [A, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hxC
      have hcomp : ContinuousOn (fun x : EuclideanSpace Real (Fin n) => g' (e x)) CE :=
        hg'cont.comp e.continuous.continuousOn hmaps
      exact hcomp
    have hgE'eq : ∀ x ∈ euclideanRelativeInterior n CE, gE' x = fE x := by
      intro x hxri
      have hxpos : e x ∈ pos := by
        have hx' : x ∈ {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
          simpa [hriCE] using hxri
        intro i
        simpa [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hx' i
      have : g' (e x) = f (e x) := hg'.2.2 (e x) (by simpa [pos] using hxpos)
      simpa [gE', fE, e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using this
    have hgE'eq' :
        ∀ x ∈ euclideanRelativeInterior n CE, gE' x = fE x := hgE'eq
    have hEqOn : ∀ x ∈ CE, gE' x = gE x := by
      intro x hxCE
      have :=
        hgEuniq gE' ⟨hgE'conv, hgE'cont, hgE'eq'⟩ x hxCE
      simpa using this
    intro x hxC
    have hxCE : e.symm x ∈ CE := by
      rw [hCE]
      change e (e.symm x) ∈ C
      rwa [e.apply_symm_apply]
    have := hEqOn (e.symm x) hxCE
    simpa [g, gE', e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using this
