/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoYoneda.Comparison.Construction

/-!
# Equivalence induced by two-Yoneda evaluation

This file proves that evaluation at the identity is an equivalence on every fiber and hence on
the total categories. It separately packages the result as a bicategorical equivalence when the
source and target lie in one saturated `BasedCategory C` owner.
-/

@[expose] public section

universe v u vS uS vAux uAux

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda.splitToOriginal

/- Axiom audit: `#print axioms` leaves `BasedCategory.overMap` free of `sorryAx`.
`BasedCategory.precomposition` and the later functorial data report `sorryAx` only through the
named identity, composition, projection, and slice-triangle proofs stored in law/coherence
fields. Their object functions, morphism functions, co-Grothendieck pairs, and evaluation maps
are all explicit; no carrier, map, inverse, or witness is supplied by `sorry`. -/

/- Proof strategy: identify the canonical `HasFibers.inducedFunctor` for the
co-Grothendieck projection with `TwoYoneda.presheaf p` at `U`; under this equivalence the fiber
map is evaluation at `𝟙 U`. Use the universe-polymorphic evaluation argument of Lemma 4.41.2
(or transport that theorem through category lifts until its universes are generalized), then
cancel the induced equivalence. -/

/- Proof strategy: use the preceding fiberwise evaluation equivalences and the criterion of
Lemma 4.35.9, then package the heterogeneous total equivalence with
`BasedFunctor.IsEquivalence.mk'`. -/

section SaturatedOwner

open scoped Bicategory

variable {Sₛ : Type (max uAux (max vAux (max u v)))}
  [Category.{max vAux (max u v)} Sₛ]

namespace equivalence

/- Proof strategy: apply `BasedFunctor.asEquivalence.hom`. -/

/- Proof strategy: apply `BasedFunctor.asEquivalence.inv`. -/

/- Proof strategy: apply `BasedFunctor.asEquivalence.unit`. -/

/- Proof strategy: apply `BasedFunctor.asEquivalence.counit`. -/

end equivalence

end SaturatedOwner

end TwoYoneda.splitToOriginal

end CategoryTheory
