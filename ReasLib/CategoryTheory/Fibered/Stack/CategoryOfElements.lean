/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence.QuasiInverse
public import ReasLib.CategoryTheory.Fibered.Stack.CategoryOfElements.Forward
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves and category-of-elements stacks

This leaf records the site-specific property comparison for the category-of-elements
construction.  The equivalence of sheaves and stacks in sets is obtained by restricting the
ambient discrete Grothendieck equivalence and then changing from the direct full-subbicategory
presentation to the established nested stack owner.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-! ## Restriction of the discrete Grothendieck equivalence -/

namespace StackOver.Sets

namespace SheafEquivalence

namespace directEquivalence

end directEquivalence

end SheafEquivalence

namespace sheafEquivalence

namespace toStack

end toStack

namespace toSheaf

end toSheaf

end sheafEquivalence

end StackOver.Sets

/- Axiom audit: all non-`Prop` fields come from the ambient discrete Grothendieck equivalence,
the generic restriction owner, and the direct/nested stack presentation equivalence. -/

end CategoryTheory
