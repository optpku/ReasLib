/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Limit interfaces for crystalline categories

This module reexports prime-local crystalline bases and crystalline objects
together with the categorical interfaces for finite nonempty limits and
colimits and preservation of limits.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Scheme.Crystalline.Base

end AlgebraicGeometry.Scheme.Crystalline.Base
