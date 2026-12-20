/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Closed
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.Transport

/-!
# Representable Modules in a Differential Graded Category

For a fixed object `x`, homogeneous precomposition makes `Hom(x, y)` a right module over the
endomorphism DGA of `x`.  Closed degree-zero postcomposition packages these modules into the
representable functor on the closed category.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

open scoped DifferentialGradedCategory

/-- The value of the right endomorphism action on a homogeneous morphism. -/
def representableActionValue (x y : C) (p q : ℤ)
    (f : homComponent x y p) (a : homComponent x x q) : homComponent x y (p + q) :=
  @castHom ℤ (fun n : ℤ ↦ x ⟶[n] y) (q + p) (p + q)
    (Int.add_comm q p) (D.comp f a)

end DifferentialGradedCategory
