/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition

/-!
# Functorial injective embeddings in Grothendieck abelian categories

In a Grothendieck abelian category, morphisms factor functorially as a monomorphism
followed by a map with the right lifting property against all monomorphisms.
`IsGrothendieckAbelian.injectiveFactorization` names this factorization data.
Factoring the zero map from `X` to the zero object gives a monomorphism from `X`
into an injective object, since the second map has the right lifting property
against all monomorphisms. `IsGrothendieckAbelian.injectiveArrow` packages this
embedding as an object of the arrow category.

## References

* The Stacks Project, [Injectives in Grothendieck categories](https://stacks.math.columbia.edu/tag/079H).
-/

@[expose] public section

namespace CategoryTheory

universe w v u

namespace IsGrothendieckAbelian

open MorphismProperty
open ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The canonical injective-presentation arrow in a Grothendieck abelian category, obtained by
functorially factoring the zero map. -/
@[stacks 079H "injective-presentation arrow"]
noncomputable def injectiveArrow (X : C) : Arrow C :=
  Arrow.mk (IsGrothendieckAbelian.monoMapFactorizationDataRlp (0 : X ⟶ (0 : C))).i

/-- The functorial factorization datum underlying the chosen Grothendieck injective embeddings. -/
noncomputable abbrev injectiveFactorization :=
  functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp

end IsGrothendieckAbelian

end CategoryTheory
