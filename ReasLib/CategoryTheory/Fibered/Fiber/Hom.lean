/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit construction of fiber morphisms

Mathlib's `Functor.Fiber.homMk` receives verticality through typeclass search. This leaf provides
the ordinary-argument constructor for arrows whose `IsHomLift` certificate is explicit data.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory.Functor.IsHomLift

variable {C : Type uC} {S : Type uS} [Category.{vC} C] [Category.{vS} S]
variable {p : S ⥤ C} {U V : C} {x y : S}

end CategoryTheory.Functor.IsHomLift

namespace CategoryTheory.Functor.Fiber.Hom

variable {C : Type uC} {S : Type uS} [Category.{vC} C] [Category.{vS} S]
variable {p : S ⥤ C} {U : C} {x y : p.Fiber U}

/-- Package an ambient arrow as a morphism in a fixed fiber using an explicit verticality
certificate. This is the ordinary-argument boundary for Mathlib's typeclass-driven
`Functor.Fiber.homMk`. -/
def mk (φ : x.1 ⟶ y.1) (hφ : p.IsHomLift (𝟙 U) φ) : x ⟶ y :=
  ⟨φ, hφ⟩

end CategoryTheory.Functor.Fiber.Hom
