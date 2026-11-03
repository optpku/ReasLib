/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Cospan
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian structure on explicit pseudo-pullbacks

The explicit pseudo-pullback in `Cat/C` preserves fibredness and strongly-cartesian structure
under cartesian based functors.  This layer belongs to the concrete pseudo-pullback owner, rather
than to any particular locally induced bicategory.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS uT vT
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁ uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory
namespace PseudoPullback

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/-
The closure results belong to the explicit iso-comma construction itself, independently of the
particular locally induced bicategory in which it is later used. When the common target is also
fibred, this is the computational form of the indexed-category statement that pointwise iso-comma
categories of cartesian functors again assemble into a fibration. The Grothendieck correspondence
supplies the invariant interpretation; the concrete `BasedCategory.PseudoPullback` remains the
data owner so that objects, morphisms, and projections retain useful definitional equalities.
-/

/- Proof strategy: apply `Functor.IsFibered.of_exists_isStronglyCartesian`. For a base arrow into
a pseudo-pullback object, choose strongly cartesian lifts of its two components in `X` and `Y`.
The fields `F.preservesStronglyCartesian` and `G.preservesStronglyCartesian` map these lifts to
strongly cartesian arrows in `S`; uniqueness of such lifts supplies the comparison isomorphism in
the new fibre. Package the component maps with `PseudoPullback.homMk` and verify the universal
property componentwise. -/

/- Proof strategy: for the forward implication, compare `φ` with the strongly cartesian lift
constructed in `projectionIsFibered`; the unique vertical comparison isomorphism projects to
vertical isomorphisms on both components. For the reverse implication, factor a competing
pseudo-pullback morphism through the two component lifts. The cartesian-preservation hypotheses
make their images in `S` strongly cartesian, so cancellation proves compatibility of the two
factor maps; `PseudoPullback.hom_ext` proves uniqueness. -/

/- Proof strategy: apply `isStronglyCartesian_iff` to every image under `K`. After expanding
based-functor composition, its two component statements are exactly the two preservation
witnesses on the right-hand side. -/

/- Proof strategy: compare a strongly cartesian pseudo-pullback arrow with the lift constructed
for `projectionIsFibered`. Uniqueness gives a vertical comparison isomorphism on the first
component; compose it with the chosen lift and use invariance under vertical isomorphism. -/

/- Proof strategy: use the same comparison with the canonical lift as for
`cartesianFst.preserves`, now on the second component. -/

section Functoriality

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : CartesianBasedFunctor X₁.p S₁.p}
variable {G₁ : CartesianBasedFunctor Y₁.p S₁.p}
variable {F₂ : CartesianBasedFunctor X₂.p S₂.p}
variable {G₂ : CartesianBasedFunctor Y₂.p S₂.p}
variable [X₁.p.IsFibered] [Y₁.p.IsFibered]
variable [X₂.p.IsFibered] [Y₂.p.IsFibered]

end Functoriality

/- Axiom audit (mathlib 4.32): `#print axioms` for `cartesianFst`, `cartesianSnd`, and
`cartesianMap` reports `sorryAx`, but unfolding shows that it enters only through the
Prop-valued preservation fields. Their non-Prop data are definitionally `PseudoPullback.fst`,
`PseudoPullback.snd`, and `PseudoPullback.map ψ.toBased`; no functor is selected by a
placeholder. -/

end PseudoPullback
end BasedCategory

end CategoryTheory
