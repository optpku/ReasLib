/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.ComparisonConstruction

/-!
# Explicit equivalence for the diagonal comparison

This module constructs the explicit inverse, unit, counit, and equivalence instance for the
canonical diagonal comparison of categorical pullbacks.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory.Limits

open Functor
open scoped CategoricalPullback

universe vA vB vC vD uA uB uC uD

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace CategoricalPullback

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DiagonalComparison

namespace Implementation

/-- The outer pullback comparison identifies the left image
`F.obj X.fst.fst` with the chosen base object. -/
private def targetLeftIso
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)
    (X : (toDiagonal F G H) ⊡ (Δₚ H)) :
    F.obj X.fst.fst ≅ X.snd :=
  (π₁ H H).mapIso X.iso

/-- The outer pullback comparison identifies the right image
`G.obj X.fst.snd` with the chosen base object. -/
private def targetRightIso
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)
    (X : (toDiagonal F G H) ⊡ (Δₚ H)) :
    G.obj X.fst.snd ≅ X.snd :=
  (π₂ H H).mapIso X.iso

/-- Composing the two outer projection isomorphisms recovers the inner
comparison object of `A ×[C] B`. -/
private def recoveredIso
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)
    (X : (toDiagonal F G H) ⊡ (Δₚ H)) :
    F.obj X.fst.fst ≅ G.obj X.fst.snd :=
  targetLeftIso F G H X ≪≫
    (targetRightIso F G H X).symm

/- Proof strategy: unfold `recoveredIso`; the hom of a composite isomorphism is the composite
of the first hom with the second inverse. -/

/- Proof strategy: unfold `targetLeftIso`, project the outer pullback compatibility equation
`f.w` to its first component with `CategoricalPullback.Hom.fst`, and simplify. -/

/- Proof strategy: unfold `targetRightIso`, project the outer pullback compatibility equation
`f.w` to its second component with `CategoricalPullback.Hom.snd`, and simplify. -/

/- Proof strategy: unfold `recoveredIso`, use `obj.iso.hom.fst` and `obj.iso.hom.snd`, then
normalize the identity and inverse factors. -/

/- Proof strategy: unfold `recoveredIso`, compose `targetLeftNaturality` with the inverse form of
`targetRightNaturality`, and reassociate. -/

-- Local declaration justification (source-local notation): this is the fixed codomain of
-- `diagonalComparison F G H` while this file builds its explicit inverse, unit, and counit.
-- Reusing the exact nested expression keeps those private data declarations definitionally on
-- the same target. The public comparison and equivalence signatures elaborate to that expression;
-- there is no independent target construction or consumer API for which a public alias would be
-- more than a wrapper.
local notation "Target(" F ", " G ", " H ")" =>
  (toDiagonal F G H) ⊡ (Δₚ H)

/-- The explicit object map of the inverse diagonal comparison. It keeps the two inner
projections and reconstructs their structural isomorphism from the two outer projections. -/
private def inverseObj
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)
    (X : Target(F, G, H)) : F ⊡ G where
  fst := X.fst.fst
  snd := X.fst.snd
  iso := recoveredIso F G H X

/- Proof strategy: apply `CategoricalPullback.hom_ext`; both visible components are identities. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext`; both components reduce to composition in
`A` and `B`. -/

/- Proof strategy: unfold `diagonalComparison` and `inverse`; the two projection isomorphisms
are reflexive. Evaluate componentwise, use `recoveredIso_comparison_hom`, and normalize
associators and unitors. -/

/- Proof strategy: unfold `recoveredIso` and `counitSourceFunctor`; use the outer pullback
relation and cancel the right projection isomorphism. -/

/- Proof strategy: project `X.iso` to both components; the first gives `targetLeftIso`, while the
second combines with `recoveredIso` to give `counitFstComponentIso`. -/

/- Proof strategy: apply nested `CategoricalPullback.hom_ext`; the inner components are
identities and the outer component is `targetLeftNaturality`. -/

/- Proof strategy: evaluate at `X` and apply nested `CategoricalPullback.hom_ext`; both visible
components reduce to identities. -/

end Implementation

/- Proof strategy: transfer the canonical instance on the forward functor of
`DiagonalComparison.equivalence F G H`, which is definitionally `diagonalComparison F G H`. -/

end DiagonalComparison

end CategoricalPullback

end CategoryTheory.Limits
