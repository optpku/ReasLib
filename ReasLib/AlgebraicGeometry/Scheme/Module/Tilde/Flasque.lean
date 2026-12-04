/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Affine module sheaves and flasque sheaves

This module re-exports the construction of the sheaf associated to a module on an affine
scheme, the theory of injective modules, and the theory of flasque sheaves. These exports
include Baer's criterion and results on sections of short exact sequences with flasque kernel.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.tilde

end AlgebraicGeometry.tilde
