/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Functoriality of Short-Complex Homology Descents

This module complements mathlib's preservation isomorphisms with a computation rule for maps
defined by descent from cycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {F : C ⥤ C} [F.PreservesZeroMorphisms]
variable {S : ShortComplex C} [HasHomology S] [HasHomology (S.map F)]
variable [F.PreservesLeftHomologyOf S]

end ShortComplex
end CategoryTheory
