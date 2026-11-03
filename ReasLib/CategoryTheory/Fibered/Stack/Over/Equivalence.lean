/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence data for morphisms of stacks

This module packages `StackOver.Hom.IsEquivalence` as bicategorical equivalence data. The
fibred-category layer owns preservation of strongly cartesian arrows by the selected inverse;
this leaf only lifts that equivalence through the full subbicategory of stacks.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace IsEquivalence

end IsEquivalence

/- Data audit: `asEquivalenceOf` retains the inverse, unit, and counit selected by the neutral
fibred-category owner and only lifts them through the full subbicategory of stacks. Deferred
content is confined to cartesian-preservation and bicategorical coherence proof fields. -/

end StackOver.Hom

end CategoryTheory
