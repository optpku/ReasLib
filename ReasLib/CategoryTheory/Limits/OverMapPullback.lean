/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * The Mathlib imports are public because `Over.map`, `Limits.pullback`, and
--   `CategoricalPullback` occur in exported types and transparent data bodies; categorical
--   pullback notation and projections come directly from `Categorical.Basic`.
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public section

/-!
# Categorical pullbacks of slice-map functors

This module identifies the categorical pullback of two functors induced by maps of slice
categories with the slice over the corresponding ordinary pullback.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section OverMapPullback

variable [Limits.HasPullbacks C]

namespace OverMapPullback

section ExplicitEquivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: take the underlying-arrow equation of `Over.w x.iso.hom`, reverse it, and
reassociate. -/

/- Proof strategy: use `Limits.pullback.hom_ext`; the first projection is `Over.w φ.fst`, and the
second combines the underlying equation of `φ.w` with `Over.w φ.snd`. -/

/- Proof strategy: apply `Over.OverMorphism.ext` and reduce to the identity law in `C`. -/

/- Proof strategy: apply `Over.OverMorphism.ext` and reduce to associativity of underlying
morphisms. -/

/- Proof strategy: use `Limits.pullback.condition` and reassociate after the identity morphism. -/

/- Proof strategy: postcompose `Over.w g` with `Limits.pullback.fst f a` and reassociate. -/

/- Proof strategy: postcompose `Over.w g` with `Limits.pullback.snd f a` and reassociate. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; all four underlying arrows are `g.left` and the
remaining equation is an identity law. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and then `Over.OverMorphism.ext` on both
projections. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and then `Over.OverMorphism.ext` on both
projections. -/

/- Proof strategy: project `objectHom` to the first pullback leg and use
`Limits.pullback.lift_fst`. -/

/- Proof strategy: project `objectHom` to the second pullback leg, then cancel the underlying
components of `x.iso.symm` and `x.iso`. -/

/- Proof strategy: apply `Over.OverMorphism.ext` and use `x.iso.hom_inv_id` on underlying
arrows. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and `Over.OverMorphism.ext`; the second
component is the underlying inverse-direction square `φ.w'`. -/

/- Proof strategy: apply `Limits.pullback.hom_ext` and use the two lift projection equations. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; both sides have underlying arrow `g.left`. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; the underlying arrow is the identity after the
two pullback projections. -/

end Implementation

/- Proof strategy: unfold the public equivalence through its private forward functor and apply
`Limits.pullback.lift_fst` to the explicitly assembled pullback lift. -/

/- Proof strategy: unfold the public equivalence through its private forward functor and apply
`Limits.pullback.lift_snd` to the explicit pullback lift. -/

/- Proof strategy: unfold the public equivalence and its private morphism assembly; the
underlying arrow supplied to `Over.homMk` is exactly `φ.fst.left`. -/

/- Proof strategy: unfold the public equivalence through its private inverse functor and read
the first object field of the categorical-pullback object. -/

/- Proof strategy: unfold the public equivalence through its private inverse functor and read
the second object field of the categorical-pullback object. -/

namespace Implementation

/- Proof strategy: unfold `forward`; both sides are the underlying arrow `φ.fst.left`. -/

end Implementation

end ExplicitEquivalence

end OverMapPullback

end OverMapPullback

end CategoryTheory
