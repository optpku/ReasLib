/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison

/-!
# Cartesian-functor reindexing comparison

This module constructs the objectwise comparison between the fiber functors induced by a
`CartesianBasedFunctor` and the reindexing functors induced by supplied cleavages.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

universe uS₁ vS₁ uS₂ vS₂

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

section ReindexMapIsoImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Axiom audit (mathlib 4.32): `#print axioms Reindex.mapIso` contains `sorryAx` while
`Map.stronglyCartesianOfLift` is deferred. The only entry point is the Prop-valued proof that the
image of the source lift is strongly cartesian; `domainIsoOfBaseIso` then feeds that witness to
`IsStronglyCartesian.map` to obtain the non-Prop comparison arrow. Consequently proving
`Map.stronglyCartesianOfLift` is a data-cleanliness priority, not merely a downstream convenience.
-/

/- Proof strategy: unfold `mapIsoAmbient` and apply
`IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift` to the identity base isomorphism. -/

/- Proof strategy: unfold `mapIsoAmbient` and apply
`IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift` to the identity base isomorphism. -/

/- Proof strategy: use `Functor.Fiber.hom_ext` and the ambient isomorphism's `hom_inv_id`. -/

/- Proof strategy: use `Functor.Fiber.hom_ext` and the ambient isomorphism's `inv_hom_id`. -/

end Implementation

end ReindexMapIsoImplementation

/- Proof strategy: unfold only the construction-level ambient comparison, apply
`IsStronglyCartesian.domainIsoOfBaseIso_hom`, and forget the fiber packaging. -/

/- Proof strategy: precompose `Reindex.mapIso.hom.fac` with the inverse comparison and
cancel the inverse-hom pair. -/

end CartesianBasedFunctor

end CategoryTheory
