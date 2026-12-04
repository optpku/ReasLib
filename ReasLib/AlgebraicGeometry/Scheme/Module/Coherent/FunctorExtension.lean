/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ProRealization
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Imports for extending functors on coherent modules

This module collects the pro-realization interface for coherent formal
modules, where quasi-coherent modules at successive stages are viewed as
an inverse system. It also re-exports additive and exact functor theory
and preservation of filtered colimits and cofiltered limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
