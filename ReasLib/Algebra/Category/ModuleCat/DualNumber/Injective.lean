/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Residue

@[expose] public section

/-!
# Self-injectivity of the dual numbers

@stack 0A5U

The field hypothesis is isolated here so that residue-module and periodic-complex consumers do
not acquire it through the foundational imports.
-/

universe u

open CategoryTheory

namespace DualNumber

variable (k : Type u) [Field k]

end DualNumber
