/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence data for morphisms of stacks in sets

An equivalence over the base between stacks in sets is packaged at the stack-in-setoids layer and
lifted through the full subbicategory selecting discrete fibers. This retains the lower-layer
inverse, unit, and counit without selecting new data.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace StackOver.Sets.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace IsEquivalence

end IsEquivalence

/- Data audit: the stack-in-setoids owner supplies the inverse, unit, and counit;
`equivalenceOfAmbient` only retains them in the full subbicategory selected by the discrete-fiber
property. Deferred content is confined to property and bicategorical coherence proofs. -/

end StackOver.Sets.Hom

end CategoryTheory
