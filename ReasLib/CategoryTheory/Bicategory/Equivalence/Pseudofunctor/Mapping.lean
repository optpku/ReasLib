/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Adjunction.Action

/-!
# Mapping bicategorical equivalences by pseudofunctors

This module owns the data-level pseudofunctorial action on bicategorical
equivalences: mapped units and counits, the mapped equivalence itself, and its
comparison with the canonical action on bicategorical adjunctions. Coherence
for identity, reversal, and composition is available in a sibling leaf.
-/

@[expose] public section

universe w v u w' v' u'

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Pseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]
variable {x y : B}

/-- The unit isomorphism obtained by mapping the unit of a bicategorical equivalence through a
pseudofunctor.

The two pseudofunctor comparisons convert the mapped identity and mapped composite to the
identity and composite in the target bicategory. -/
@[stacks 0040 "mapped unit of a bicategorical equivalence"]
def mapEquivalence.unitIso (F : Pseudofunctor B C) (e : x ≌ y) :
    𝟙 (F.obj x) ≅ F.map e.hom ≫ F.map e.inv :=
  (F.mapId x).symm ≪≫ F.map₂Iso e.unit ≪≫
    F.mapComp e.hom e.inv

/-- The counit isomorphism obtained by mapping the counit of a bicategorical equivalence through
a pseudofunctor. -/
@[stacks 0040 "mapped counit of a bicategorical equivalence"]
def mapEquivalence.counitIso (F : Pseudofunctor B C) (e : x ≌ y) :
    F.map e.inv ≫ F.map e.hom ≅ 𝟙 (F.obj y) :=
  (F.mapComp e.inv e.hom).symm ≪≫
    F.map₂Iso e.counit ≪≫ F.mapId y

/- Proof strategy: unfold `mapEquivalence.unitIso` and use the hom projections of composite
isomorphisms and `Pseudofunctor.map₂Iso`. -/

/- Proof strategy: unfold `mapEquivalence.unitIso` and use the inverse projections of composite
isomorphisms and `Pseudofunctor.map₂Iso`. -/

/- Proof strategy: unfold `mapEquivalence.counitIso` and use the hom projections of composite
isomorphisms and `Pseudofunctor.map₂Iso`. -/

/- Proof strategy: unfold `mapEquivalence.counitIso` and use the inverse projections of composite
isomorphisms and `Pseudofunctor.map₂Iso`. -/

/- Proof strategy: take homs of both sides, identify them with the left triangle of
`F.mapAdjunction e.toAdjunction`, and use that every constituent of the mapped unit and counit is
invertible. -/

/- Proof strategy: unfold `mapEquivalence` and read its forward-morphism field. -/

/- Proof strategy: unfold `mapEquivalence` and read its inverse-morphism field. -/

/- Proof strategy: unfold `mapEquivalence` and read its unit field. -/

/- Proof strategy: unfold `mapEquivalence` and read its counit field. -/

/- Proof strategy: extensionality reduces the statement to the hom components of
`mapEquivalence.unitIso` and `mapEquivalence.counitIso`, which are the unit and counit used by
`Pseudofunctor.mapAdjunction`. -/

/- Data audit (mathlib 4.32): `mapEquivalence.unitIso`, `mapEquivalence.counitIso`, and
`mapEquivalence` expose the mapped forward and inverse morphisms and both directions of the
mapped unit and counit explicitly. Their `sorryAx` is confined to the Prop-valued triangle
field; the comparison maps used in the data come from `Pseudofunctor.mapAdj`. -/

end Pseudofunctor

end CategoryTheory
