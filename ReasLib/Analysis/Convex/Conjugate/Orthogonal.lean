/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Affine
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Orthogonal symmetry of Fenchel conjugates

Fenchel conjugation on finite real coordinate spaces commutes with
precomposition by a dot-product-preserving isometry. Invariance under
a set of these isometries therefore passes to the conjugate. Biconjugation
gives the converse for lower semicontinuous convex functions that never
take negative infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped Matrix

namespace ERealConvex

/-- A function `f` on `ℝ^n` is *symmetric with respect to a set `G` of orthogonal linear
transformations* if it is invariant under every element of `G`, i.e. `f (g x) = f x` for all
`g ∈ G` and all `x`. -/
def IsSymmetricWrtOrthogonalSet {α : Type*} (n : Nat)
    (G : Set ((Fin n → Real) ≃ₗᵢ[ℝ] (Fin n → Real)))
    (f : (Fin n → Real) → α) : Prop :=
  ∀ g ∈ G, ∀ x : Fin n → Real, f (g x) = f x

/-- If `g` preserves dot products, then `g.symm` is the adjoint of `g` for the dot product. -/
private lemma dotProduct_orthogonal_symm_apply {n : Nat}
    (g : (Fin n → Real) ≃ₗᵢ[ℝ] (Fin n → Real))
    (hg : ∀ x y : Fin n → Real, (g x) ⬝ᵥ (g y) = x ⬝ᵥ y) :
    ∀ x y : Fin n → Real, (g x) ⬝ᵥ y = x ⬝ᵥ (g.symm y) := by
  intro x y
  simpa using (hg x (g.symm y))

end ERealConvex

/-- The Fenchel conjugate commutes with precomposition by an "orthogonal" map (for the dot
product): the dual argument is transformed by the inverse of the adjoint, which is `g`. -/
lemma fenchelConjugate_precomp_orthogonal (n : Nat) (f : (Fin n → Real) → EReal)
    (g : (Fin n → Real) ≃ₗᵢ[ℝ] (Fin n → Real))
    (hAStar : ∀ x y : Fin n → Real, (g x) ⬝ᵥ y = x ⬝ᵥ (g.symm y)) :
    ERealConvex.fenchelConjugate (fun x => f (g x)) = fun xStar => ERealConvex.fenchelConjugate f (g xStar) := by
  classical
  -- Specialize the affine change of variables with `h = f`, `a = 0`, `aStar = 0`, `α = 0`, and `AStar = g.symm`.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (fenchelConjugate_affineTransform (n := n) (h := f) (A := g.toLinearEquiv)
      (AStar := g.symm.toLinearEquiv) (hAStar := hAStar) (a := 0) (aStar := 0) (α := 0))

namespace ERealConvex

/-- If `f` is invariant under a set `G` of dot-product-orthogonal maps, then its Fenchel conjugate
is invariant under `G`. -/
lemma IsSymmetricWrtOrthogonalSet.fenchelConjugate (n : Nat)
    (G : Set ((Fin n → Real) ≃ₗᵢ[ℝ] (Fin n → Real))) (f : (Fin n → Real) → EReal)
    (hG :
      ∀ g ∈ G, ∀ x y : Fin n → Real, (g x) ⬝ᵥ (g y) = x ⬝ᵥ y) :
    IsSymmetricWrtOrthogonalSet n G f →
      IsSymmetricWrtOrthogonalSet n G (ERealConvex.fenchelConjugate f) := by
  intro hfG g hg xStar
  have hAStar :
      ∀ x y : Fin n → Real, (g x) ⬝ᵥ y = x ⬝ᵥ (g.symm y) :=
    dotProduct_orthogonal_symm_apply (g := g) (hg := hG g hg)
  have hconj :=
    fenchelConjugate_precomp_orthogonal (n := n) (f := f) (g := g) (hAStar := hAStar)
  have hpre : (fun x : Fin n → Real => f (g x)) = f := by
    funext x
    exact hfG g hg x
  have hconj_apply := congrArg (fun F => F xStar) hconj
  -- Apply orthogonal covariance and use `f ∘ g = f`.
  simpa [hpre] using hconj_apply.symm

/-- A lower semicontinuous convex function that avoids `⊥` is invariant under a set of
dot-product-preserving isometries if and only if its Fenchel conjugate is invariant. -/
theorem isSymmetricWrtOrthogonalSet_iff_conjugate (n : Nat)
    (G : Set ((Fin n → Real) ≃ₗᵢ[ℝ] (Fin n → Real)))
    (f : (Fin n → Real) → EReal)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : ConvexFunction f)
    (hf_ne_bot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal))
    (hG :
      ∀ g ∈ G, ∀ x y : Fin n → Real, (g x) ⬝ᵥ (g y) = x ⬝ᵥ y) :
    IsSymmetricWrtOrthogonalSet n G f ↔
      IsSymmetricWrtOrthogonalSet n G (ERealConvex.fenchelConjugate f) := by
  constructor
  · intro hfG
    exact
      IsSymmetricWrtOrthogonalSet.fenchelConjugate (n := n) (G := G)
        (f := f) (hG := hG) hfG
  · intro hfStarG
    have hfBiG :
        IsSymmetricWrtOrthogonalSet n G (ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f)) :=
      IsSymmetricWrtOrthogonalSet.fenchelConjugate (n := n) (G := G)
        (f := ERealConvex.fenchelConjugate f) (hG := hG) hfStarG
    have hbiconj :
        ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f :=
      fenchelConjugate_biconjugate_eq_of_closedConvex (n := n) (f := f) (hf_closed := hf_closed)
        (hf_convex := hf_convex) (hf_ne_bot := hf_ne_bot)
    simpa [hbiconj] using hfBiG

end ERealConvex
