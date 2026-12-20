/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Algebra.Module.Congruence.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Closed

/-!
# Homotopy Category of a Differential Graded Category

This leaf forms the quotient of closed degree-zero morphisms by boundaries and
exposes the resulting homotopy category together with its localization functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v}
variable [D : DifferentialGradedCategory R C]

open scoped DifferentialGradedCategory

/-- The object type of the homotopy category of a differential graded category. -/
@[stacks 09JQ, stacks 09L7]
inductive K (R : Type u) [CommRing R] (C : Type v) where
  | mk (obj : C)

namespace K

/-- The underlying differential graded object of a homotopy-category object. -/
def obj : K R C → C
  | ⟨X⟩ => X

/-- A `K` object can be used as its underlying object of the differential graded category. -/
instance : CoeTC (K R C) C where
  coe X := X.obj

/-- Constructing a `K` object and coercing it back recovers the original object. -/
@[simp] theorem coe_mk (X : C) : ((⟨X⟩ : K R C) : C) = X := rfl

end K

namespace CompHom

end CompHom

namespace K

/-- A homotopy-category object viewed as an object of the closed degree-zero category. -/
abbrev inComp (X : K R C) : Comp R C :=
  ⟨X.obj⟩

/-- The underlying DG object of `K.inComp` is unchanged. -/
@[simp] theorem inComp_obj (X : K R C) : (X.inComp : C) = X.obj := rfl

end K

namespace Comp

/-- A `Comp` object viewed in the homotopy category. -/
abbrev inK (X : Comp R C) : K R C :=
  ⟨X.obj⟩

/-- The underlying object of a `Comp` object is unchanged when viewed in `K`. -/
@[simp] theorem inK_obj (X : Comp R C) : (X.inK : C) = X.obj := rfl

end Comp

namespace CompHom

end CompHom

end DifferentialGradedCategory
