/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Functor
public import ReasLib.Algebra.Homology.DerivedCategory.ProjectiveAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective-amplitude splittings from derived Ext

@stack 0A5P
@stack 0G97
@stack 0G98

This leaf owns the two truncation-splitting criteria obtained from the functor
`DerivedCategory.Ext.addCommGrpFunctor`.  The first assumes preservation of monomorphisms; the
second specializes to a zero Ext functor and removes the degree-`a` cohomology summand.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.ProjectiveAmplitude

open DerivedCategory.TStructure

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory.ProjectiveAmplitude

namespace CategoryTheory

open scoped DerivedExt

variable {R : Type u} [Ring R]

end CategoryTheory
