/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.RingTheory.GenericFlatness.FiniteType

/-!
# Generic flatness and cokernels

This module re-exports submodule localization, flat modules, and the generic
flatness API for finite-type algebras. These imports provide the setting for
studying how localization and flatness interact with the quotient of a module
by the image of a linear map.
-/

@[expose] public section

universe uR uA uB uM uN

namespace LinearMap

end LinearMap
