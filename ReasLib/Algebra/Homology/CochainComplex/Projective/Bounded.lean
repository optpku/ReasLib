/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded complexes of projective objects

This file owns the fixed-interval representative used by projective-amplitude statements.  The
support bounds and termwise projectivity are carried by the bundled object, so downstream APIs can
use the corresponding instances without rebuilding local `letI` declarations.
@stack 0A5N
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- Definition 15.69.1 (0A5N): complexes supported in `[a, b]` with projective terms. -/
@[stacks 0A5N "bounded projective representative"]
def projectiveIn (a b : ℤ) : ObjectProperty (CochainComplex C ℤ) :=
  (strictlyGE C a ⊓ strictlyLE C b) ⊓
    termsIn (isProjective C)

/-- The full subcategory of complexes of projectives supported in `[a, b]`. -/
@[stacks 0A5N "bounded projective representatives"]
abbrev ProjectiveIn (a b : ℤ) :=
  (projectiveIn C a b).FullSubcategory

namespace ProjectiveIn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {a b : ℤ}

/-- The canonical inclusion of bounded projective complexes into all cochain complexes. -/
@[stacks 0A5N "inclusion of bounded projective representatives"]
abbrev ι (a b : ℤ) : ProjectiveIn C a b ⥤ CochainComplex C ℤ :=
  ObjectProperty.ι _

end ProjectiveIn

end CochainComplex
