/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
public import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic

/-!
# Dense domains and closure of slice derivatives

At a finite point of a convex function with dense effective domain, the upper
directional derivative also has dense effective domain. If the subgradient
inequality set is empty, its derivative has an epigraph closure that is
identically negative infinity. For a concave first slice, an empty
supergradient set has the same constant support function and yields the same
value for the convex closure of the reflected derivative.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 35.
-/

@[expose] public noncomputable section

namespace Bifunction

/-- if an improper convex function attains `⊥` and its effective domain
is dense, then the epigraph-closure hull is the constant `⊥` function. -/
lemma epigraphClosureInf_eq_bot_of_dense_domain
    {m : ℕ} {D : (Fin m → ℝ) → EReal}
    (hImproper : ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) D)
    (hBot : ∃ y : Fin m → ℝ, D y = (⊥ : EReal))
    (hDense : closure (effectiveDomain (Set.univ : Set (Fin m → ℝ)) D) = Set.univ) :
    epigraphClosureInf D = fun _ => (⊥ : EReal) := by
  have hClosure :
      closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) D) =
        (Set.univ : Set ((Fin m → ℝ) × ℝ)) :=
    closure_epigraph_univ_of_exists_bot (f := D) hImproper hBot hDense
  funext x
  -- Once the real epigraph closure is all of `ℝ^m × ℝ`, every real height bounds the slice
  -- infimum from above, so the hull value must be `⊥`.
  apply ereal_eq_bot_of_le_all_coe
  intro r
  have hrClosure :
      (x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) D) := by
    simpa [hClosure]
  have hrEpigraph :
      (x, r) ∈ epigraph (S := (Set.univ : Set (Fin m → ℝ))) (epigraphClosureInf D) := by
    rw [closure_epigraph_eq_epigraph_sInf (f := D)]
    exact hrClosure
  exact (mem_epigraph_univ_iff (f := epigraphClosureInf D)).1 hrEpigraph

/-- once the reflected convex slice `g` has dense effective domain, the
relative-interior transport from Theorem 23.3 forces the effective domain of its directional
derivative `y ↦ g'(x; y)` to be dense as well. -/
lemma dense_domain_directionalDerivative
    {m : ℕ} {g : (Fin m → ℝ) → EReal} {x : Fin m → ℝ}
    (hg : ConvexFunction g)
    (hx : g x ≠ (⊤ : EReal) ∧ g x ≠ (⊥ : EReal))
    (hDense :
      closure (effectiveDomain (Set.univ : Set (Fin m → ℝ)) g) = Set.univ) :
    closure (effectiveDomain (Set.univ : Set (Fin m → ℝ))
      (upperDirectionalDerivativeAt g x)) = Set.univ := by
  let domg : Set (Fin m → ℝ) := effectiveDomain (Set.univ : Set (Fin m → ℝ)) g
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let D : (Fin m → ℝ) → EReal := upperDirectionalDerivativeAt g x
  let C : Set (EuclideanSpace ℝ (Fin m)) :=
    e.symm '' domg
  have hdomgConv : Convex ℝ domg :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin m → ℝ))) (f := g) hg
  have hCconv : Convex ℝ C := by
    -- Pull convexity of `dom g` back through the Euclidean-space identification.
    simpa [C, e] using hdomgConv.linear_image e.symm.toLinearMap
  have hcl_C : closure C = Set.univ := by
    -- The dense-domain hypothesis on `g` is preserved by the Euclidean homeomorphism.
    calc
      closure C = e.symm '' closure domg := by
        simpa [C, e] using (e.symm.toHomeomorph.image_closure domg).symm
      _ = e.symm '' (Set.univ : Set (Fin m → ℝ)) := by
        simp [hDense, domg]
      _ = (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
        ext z
        constructor
        · intro _hz
          simp
        · intro _hz
          exact ⟨e z, by simp⟩
  have hcl_ri :
      closure (euclideanRelativeInterior m C) =
        (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
    -- Convex sets and their relative interiors have the same closure.
    simpa [hcl_C] using
      (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq m C hCconv).1
  let A : Set (Fin m → ℝ) :=
    (fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ) - x) '' euclideanRelativeInterior m C
  have hA_dense : Dense A := by
    -- Translating the dense relative interior of `dom g` produces a dense family of directions.
    have hdenseRange :
        DenseRange (fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ) - x) := by
      intro y
      refine subset_closure ?_
      refine ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)).symm (y + x), ?_⟩
      simp
    have hcont :
        Continuous (fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ) - x) := by
      convert ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)).continuous.sub
        (continuous_const (y := x))) using 1
      funext z
      rfl
    have hri_dense : Dense (euclideanRelativeInterior m C) := by
      intro z
      simpa [hcl_ri]
    simpa [A] using
      (DenseRange.dense_image
        (f := fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ) - x)
        hdenseRange hcont hri_dense)
  have hA_subset :
      A ⊆ effectiveDomain (Set.univ : Set (Fin m → ℝ)) D := by
    intro y hy
    rcases hy with ⟨z, hzri, rfl⟩
    have hzriFin :
        (z : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m domg := by
      -- Convert the Euclidean-space relative-interior point back to the `Fin m → ℝ` model.
      exact
        (mem_euclideanRelativeInterior_fin_iff (n := m) (C := domg) (x := (z : Fin m → ℝ))).2
          (by simpa [C, e] using hzri)
    have hzriD :
        ((z : Fin m → ℝ) - x) ∈
          euclideanRelativeInterior_fin m
            (effectiveDomain (Set.univ : Set (Fin m → ℝ)) D) := by
      -- Theorem 23.3 transports relative-interior domain points of `g` to relative-interior
      -- directions of `D`.
      simpa [D, domg] using
        ERealConvex.sub_mem_ri_directional_domain
          g hg x (z : Fin m → ℝ) hx hzriFin
    have hzriDE :
        e.symm ((z : Fin m → ℝ) - x) ∈
          euclideanRelativeInterior m
            (e.symm '' effectiveDomain (Set.univ : Set (Fin m → ℝ)) D) := by
      exact
        (mem_euclideanRelativeInterior_fin_iff
          (n := m) (C := effectiveDomain (Set.univ : Set (Fin m → ℝ)) D)
          (x := ((z : Fin m → ℝ) - x))).1 hzriD
    have hzmem :
        e.symm ((z : Fin m → ℝ) - x) ∈
          e.symm '' effectiveDomain (Set.univ : Set (Fin m → ℝ)) D :=
      (euclideanRelativeInterior_subset_closure m
        (e.symm '' effectiveDomain (Set.univ : Set (Fin m → ℝ)) D)).1 hzriDE
    rcases hzmem with ⟨w, hw, hwEq⟩
    have hEq : w = ((z : Fin m → ℝ) - x) := e.symm.injective hwEq
    simpa [hEq] using hw
  have hDenseDomD :
      Dense (effectiveDomain (Set.univ : Set (Fin m → ℝ)) D) :=
    Dense.mono hA_subset hA_dense
  ext y
  constructor
  · intro hy
    simp
  · intro _hy
    exact hDenseDomD y

/-- once the reflected slice `g` has dense effective domain, the empty
subdifferential branch collapses `epigraphClosureInf (g'(x; ·))` to the constant `⊥` function. -/
lemma epigraphClosure_directional_eq_bot_of_empty_subgradient
    {m : ℕ} {g : (Fin m → ℝ) → EReal} {x : Fin m → ℝ}
    (hg : ConvexFunction g)
    (hx : g x ≠ (⊤ : EReal) ∧ g x ≠ (⊥ : EReal))
    (hsubEmpty : subgradientInequalitySet g x = ∅)
    (hDense :
      closure (effectiveDomain (Set.univ : Set (Fin m → ℝ)) g) = Set.univ) :
    epigraphClosureInf (upperDirectionalDerivativeAt g x) = fun _ => (⊥ : EReal) := by
  let D : (Fin m → ℝ) → EReal := upperDirectionalDerivativeAt g x
  have h23Empty :=
    (ERealConvex.subdiff_or_directional_infinite
      g hg x hx).2 (Set.not_nonempty_iff_eq_empty.mpr hsubEmpty)
  rcases h23Empty.1 with ⟨y0, hy0Bot, _hy0Top⟩
  have hDImproper : ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) D := by
    -- Empty subdifferential is exactly the improper branch of Theorem 23.3.
    exact
      ERealConvex.directional_improper_of_subdiff_empty
        g hg x hx (Set.not_nonempty_iff_eq_empty.mpr hsubEmpty)
  have hDenseD :
      closure (effectiveDomain (Set.univ : Set (Fin m → ℝ)) D) = Set.univ :=
    dense_domain_directionalDerivative
      (g := g) (x := x) hg hx hDense
  -- The dense-domain Chapter 2 lemma now applies directly to `D`.
  exact
    epigraphClosureInf_eq_bot_of_dense_domain
      (D := D) hDImproper ⟨y0, hy0Bot⟩ hDenseD



/-- Empty first supergradient sets have constantly bottom support. -/
theorem firstSupport_eq_bot_of_empty {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u v} (h : firstSupergradients K u v = ∅) :
    SupportFunction.coordinate (firstSupergradients K u v) = fun _ => ⊥ := by
  funext y
  simp [SupportFunction.coordinate_apply,h]

/-- When the first slice has no supporting vector, its reflected derivative has constantly bottom convex closure. -/
theorem convexClosure_reflectedDerivative_eq_bot {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hs : ∀ b, ConvexFunction (fun a => -K a b)) {u v}
    (hf : K u v ≠ ⊤ ∧ K u v ≠ ⊥) (h : firstSupergradients K u v = ∅) :
    convexFunctionClosure (reflectedDirectionalDerivative K u v) = fun _ => ⊥ :=
  (convexClosure_reflectedDerivative_eq_support hs hf).trans (firstSupport_eq_bot_of_empty h)

/-- With no first supergradient, checking equality with its support reduces to checking
that all values of the candidate function equal bottom. -/
theorem eq_firstSupport_iff_eq_bot {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u v} (f : (Fin m → ℝ) → EReal) (h : firstSupergradients K u v = ∅) :
    f = SupportFunction.coordinate (firstSupergradients K u v) ↔ f = fun _ => ⊥ := by
  rw [firstSupport_eq_bot_of_empty h]

/-- The real-epigraph closure infimum equals the chosen lower semicontinuous hull. -/
theorem epigraphClosureInf_eq_lowerSemicontinuousHull {m : ℕ} (φ : (Fin m → ℝ) → EReal) :
    epigraphClosureInf φ = lowerSemicontinuousHull φ :=
  (epigraphClosureInf_eq_envelope φ).trans (lowerSemicontinuousHull_eq_envelope φ).symm

end Bifunction
