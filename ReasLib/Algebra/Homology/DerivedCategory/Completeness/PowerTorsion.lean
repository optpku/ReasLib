/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Uniform annihilation of derived-complete power-torsion modules

A derived-complete module which is power-torsion for a finitely generated ideal is annihilated by
one uniform power of that ideal.

@stack 0CQY
-/

@[expose] public section

universe u v

namespace ModuleCat.IsDerivedCompleteWithRespectTo

variable {A : Type u} [CommRing A]

end ModuleCat.IsDerivedCompleteWithRespectTo
