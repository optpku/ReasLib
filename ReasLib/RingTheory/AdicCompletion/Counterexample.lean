/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Adic completion, flatness, and localization

This module re-exports submodule spans and adic completion as the inverse limit
of quotients by powers of an ideal acting on a module. It also re-exports
flatness of modules and localization of a ring at the powers of an element.
-/

@[expose] public section

universe u

namespace AdicCompletion

end AdicCompletion

namespace IsAdicComplete

end IsAdicComplete
