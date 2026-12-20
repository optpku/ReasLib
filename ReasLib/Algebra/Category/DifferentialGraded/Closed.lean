/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.DegreeZero

/-!
# Closed Degree-Zero Morphisms in a Differential Graded Category

This leaf constructs the category `Comp` of objects of a differential graded
category and its closed degree-zero morphisms.  The homotopy quotient belongs
to `DifferentialGraded/Homotopy`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v}

open scoped DifferentialGradedCategory

/-- Definition 22.26.3 (Tag `09L7`): the object type of the category of closed degree-zero
morphisms. -/
@[stacks 09L7]
structure Comp (R : Type u) [CommRing R] (C : Type v) where
  /-- The underlying object of the differential graded category. -/
  obj : C

namespace Comp

/-- A `Comp` object can be used as its underlying object of the differential graded category. -/
instance : CoeTC (Comp R C) C where
  coe X := X.obj

/-- Constructing a `Comp` object and coercing it back recovers the original object. -/
@[stacks 09L7 "closed-category object coercion", simp]
theorem coe_mk (X : C) : ((⟨X⟩ : Comp R C) : C) = X := rfl

end Comp

variable [D : DifferentialGradedCategory R C]

namespace CompHom

end CompHom

namespace Comp

end Comp

namespace Comp

end Comp

end DifferentialGradedCategory
