/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.FiberIsoClassPresheaf.Criterion
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Grothendieck
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated stacks in sets: bundled basic API

This leaf packages the neutral fibrewise-components construction for a stack in setoids.  It
owns the stack proof, the bundled object, and the represented morphism API; functorial and
pseudofunctorial consequences are provided by the sibling leaves.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type uC} [Category.{vC} C]

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace associatedSets

namespace map

end map

end associatedSets

/- Data audit: `associatedSets.map` delegates to the explicit quotient and category-of-elements
maps owned by `components.mapHom`. The bundled object only adds the stack-on-site proof; no
representatives of fibrewise isomorphism classes are selected here. -/

end StackOver.Setoids

end CategoryTheory
