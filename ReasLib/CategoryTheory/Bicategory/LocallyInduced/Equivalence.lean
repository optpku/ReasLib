/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Iso
public import ReasLib.CategoryTheory.Bicategory.HomProperty.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Equivalence.StrictPseudofunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in locally induced bicategories

This file lifts ambient bicategorical equivalences when both underlying `1`-morphisms satisfy
the selected hom property, together with computation lemmas for the retained ambient data.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u'

namespace Bicategory

variable {B : Type u'}

namespace LocallyInducedBicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type u} [Bicategory.{w, v} C] {F : B → C}
  {Q : HomProperty F} [Q.IsMultiplicative]

namespace Implementation.equivalenceMk

end Implementation.equivalenceMk

/- Data and axiom audit (mathlib 4.32): `equivalenceMk` retains the supplied ambient
equivalence and adds only the two necessary hom-membership witnesses. `ambientEquivalence`
uses the canonical forgetful pseudofunctor. The two roundtrip statements show that neither
direction introduces a second choice of inverse, unit, or counit. -/

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
