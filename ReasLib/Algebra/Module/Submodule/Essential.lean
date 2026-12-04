/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Submodule lattice for essentiality

This module re-exports the complete lattice of submodules ordered by
inclusion. Its intersections and zero submodule supply the operations for
expressing essentiality: an essential submodule meets every nonzero
submodule in a nonzero intersection.
-/

@[expose] public section

universe u v

