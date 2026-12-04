/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing

/-!
# Flatness and the Noether pairing

This module combines the Noether pairing interface with flat module theory.
It brings the annihilator base-change imports for the Noether different
together with flatness, which ensures that tensoring preserves injections.
-/

@[expose] public section

open AlgebraicGeometry

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
