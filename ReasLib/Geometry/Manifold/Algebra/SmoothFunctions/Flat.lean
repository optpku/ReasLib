/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Smooth function algebras and flat modules

This module reexports pointwise algebraic structures on `C^n` maps, together
with the basic theory of projective and flat modules and finite generation.
The module-theoretic results include lifting along surjections for projective
modules and preservation of injective linear maps under tensoring with a flat
module.
-/

@[expose] public section

universe u

open scoped Manifold ContDiff

namespace ContMDiffMap

end ContMDiffMap
