/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain Complexes with a Fixed Strict Bound

This file packages strict upper and lower bounds at a specified degree as
object properties and full subcategories of cochain complexes.  Unlike
`CochainComplex.Minus` and `CochainComplex.Plus`, these categories retain the
cutoff as part of their type, so downstream constructions can recover the
corresponding `IsStrictlyLE` or `IsStrictlyGE` instance canonically.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- The object property of cochain complexes strictly supported in degrees at
most the fixed cutoff `n`. -/
@[stacks 0159 "strict upper bound at a fixed degree"]
def strictlyLE (n : ℤ) : ObjectProperty (CochainComplex C ℤ) :=
  fun K => K.IsStrictlyLE n

/-- The full subcategory of cochain complexes strictly supported in degrees
at most the fixed cutoff `n`. -/
@[stacks 0159 "cochain complexes with a fixed strict upper bound"]
abbrev StrictlyLE (n : ℤ) :=
  (strictlyLE C n).FullSubcategory

namespace StrictlyLE

variable {C}

variable (C) in
/-- The inclusion of cochain complexes with fixed strict upper bound `n` into
all cochain complexes. -/
@[stacks 0159 "inclusion of complexes with a fixed strict upper bound"]
def inclusion (n : ℤ) : StrictlyLE C n ⥤ CochainComplex C ℤ :=
  (strictlyLE C n).ι

/-- Bundle a cochain complex equipped with a strict upper bound at the fixed
cutoff `n`. -/
@[stacks 0159 "bundle a complex with a fixed strict upper bound"]
def ofBounds (K : CochainComplex C ℤ) (n : ℤ) [bound : K.IsStrictlyLE n] :
    StrictlyLE C n :=
  ⟨K, bound⟩

end StrictlyLE

/-- The object property of cochain complexes strictly supported in degrees at
least the fixed cutoff `n`. -/
@[stacks 0159 "strict lower bound at a fixed degree"]
def strictlyGE (n : ℤ) : ObjectProperty (CochainComplex C ℤ) :=
  fun K => K.IsStrictlyGE n

/-- The full subcategory of cochain complexes strictly supported in degrees
at least the fixed cutoff `n`. -/
@[stacks 0159 "cochain complexes with a fixed strict lower bound"]
abbrev StrictlyGE (n : ℤ) :=
  (strictlyGE C n).FullSubcategory

namespace StrictlyGE

variable {C}

variable (C) in
/-- The inclusion of cochain complexes with fixed strict lower bound `n` into
all cochain complexes. -/
@[stacks 0159 "inclusion of complexes with a fixed strict lower bound"]
def inclusion (n : ℤ) : StrictlyGE C n ⥤ CochainComplex C ℤ :=
  (strictlyGE C n).ι

/-- Bundle a cochain complex equipped with a strict lower bound at the fixed
cutoff `n`. -/
@[stacks 0159 "bundle a complex with a fixed strict lower bound"]
def ofBounds (K : CochainComplex C ℤ) (n : ℤ) [bound : K.IsStrictlyGE n] :
    StrictlyGE C n :=
  ⟨K, bound⟩

end StrictlyGE

end CochainComplex
