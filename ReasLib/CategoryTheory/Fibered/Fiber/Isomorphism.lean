/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms in a fiber

The standard fiber inclusion preserves and reflects invertibility.  The
reflection direction uses that the inverse of a vertical isomorphism is again
vertical.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory.Functor.Fiber

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C} {U : C} {x y : p.Fiber U}

/- Data audit: `isoMk` stores exactly the supplied ambient isomorphism. Its inverse arrow is the
ambient inverse, while verticality and the two inverse laws are confined to proof fields. -/

end CategoryTheory.Functor.Fiber
