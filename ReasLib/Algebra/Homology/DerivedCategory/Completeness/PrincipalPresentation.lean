/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Category
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentations of modules complete for a principal ideal

A module is derived complete for a regular principal element exactly when it has a short exact
presentation by ordinarily complete modules with no torsion for that element.

@stack 09AT
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

universe u

namespace ModuleCat.IsDerivedCompleteWithRespectTo

variable {A : Type u} [CommRing A]

end ModuleCat.IsDerivedCompleteWithRespectTo
