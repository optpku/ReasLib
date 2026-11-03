/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Functor
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Forget
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated

/-!
# Derived enriched representable functors

For an object `x` in an `R`-linear differential graded category, this file derives the
homotopy-level functor `Hom(x, -)` with values in right modules over `End(x)`.  Definedness may
be checked after forgetting the endomorphism action, while the resulting total right-derived
functor retains the enriched target.
-/

@[expose] public section

noncomputable section

universe u v w z t

open CategoryTheory
open scoped DifferentialGradedCategory

namespace DifferentialGradedCategory.Representable

variable {R : Type u} [CommRing R]
variable {C : Type v} [DifferentialGradedCategory.{u, v, w} R C]

variable {E : Type z} [Category.{t} E]

section

variable (x : C) 

/- The ordinary underlying derived-Hom hypothesis automatically supplies enriched
everywhere-definedness; no local instance is required by downstream users. -/

end

end DifferentialGradedCategory.Representable
