/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded

/-!
# Degree-Zero Category of a Differential Graded Category

This leaf isolates the ordinary category formed from all degree-zero morphisms
of a differential graded category.  The closed subcategory and its homotopy
quotient live in later leaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v}

open scoped DifferentialGradedCategory

/-- The category with the same objects as a differential graded category and all
degree-zero morphisms. -/
@[stacks 09L7 "degree-zero category of a differential graded category"]
structure DegreeZero (R : Type u) [CommRing R] (C : Type v) where
  /-- The underlying object of the differential graded category. -/
  obj : C

namespace DegreeZero

/-- A `DegreeZero` object can be used as its underlying object of the differential graded
category. -/
@[stacks 09L7 "degree-zero object coercion"]
instance : CoeTC (DegreeZero R C) C where
  coe X := X.obj

end DegreeZero

variable [D : DifferentialGradedCategory R C]

namespace DegreeZero

/-- All degree-zero morphisms form the degree-zero category of a differential graded category. -/
@[stacks 09L7 "category structure on all degree-zero morphisms"]
instance : Category (DegreeZero R C) where
  Hom X Y := ((X : C) ⟶[0] (Y : C))
  id X := D.id X
  comp f g := D.comp g f
  id_comp f := D.comp_id f
  comp_id f := D.id_comp f
  assoc f g h := D.comp_assoc_zero h g f

/-- The additive commutative group on a degree-zero hom-space. -/
@[stacks 09L7 "additive degree-zero hom groups"]
instance degreeZeroHomAddCommGroup (X Y : DegreeZero R C) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs <| AddCommGroup (X.obj ⟶[0] Y.obj)

/-- The canonical `R`-module structure on a degree-zero hom-space. -/
@[stacks 09L7 "module structure on degree-zero hom groups"]
instance degreeZeroHomModule (X Y : DegreeZero R C) : Module R (X ⟶ Y) :=
  inferInstanceAs <| Module R (X.obj ⟶[0] Y.obj)

end DegreeZero

end DifferentialGradedCategory
