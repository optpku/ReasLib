/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Module-linear functors

For preadditive categories linear over a semiring `R`, a functor is
`CategoryTheory.Functor.ModuleLinear` if it preserves addition and scalar
multiplication of morphisms. Equivalently, its action on each hom-set is an
`R`-module homomorphism.
-/

@[expose] public section

universe uR uC vC uD vD

namespace CategoryTheory.Functor

variable (R : Type uR) [Semiring R]
variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable [Preadditive C] [Preadditive D]
variable [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]

/--
A functor between `R`-linear categories is module-linear over `R` when it is
both additive and `R`-linear, equivalently when each induced map
`F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)` is an `R`-module homomorphism.
-/
class ModuleLinear (F : C ⥤ D) : Prop extends F.Additive, F.Linear R

section

variable {R : Type uR} [CommRing R]

end

end CategoryTheory.Functor
