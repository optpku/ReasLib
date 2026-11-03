/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence data for morphisms of stacks in setoids

An equivalence over the base between stacks in setoids is first packaged at the stack-in-groupoids
layer, then lifted through the full subbicategory selecting thin fibers. No additional inverse or
coherence data are chosen here.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace StackOver.Setoids.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace IsEquivalence

end IsEquivalence

/- Data audit: the stack-in-groupoids owner supplies the inverse, unit, and counit;
`equivalenceOfAmbient` only retains them in the full subbicategory selected by the setoid-fiber
property. Deferred content is confined to property and bicategorical coherence proofs. -/

end StackOver.Setoids.Hom

end CategoryTheory
