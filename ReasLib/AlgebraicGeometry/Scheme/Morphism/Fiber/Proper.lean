/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Scheme-theoretic fibers and proper morphisms

This module re-exports Mathlib's construction of the fiber over a point by base change
to its residue field. It also re-exports properness for scheme morphisms, defined by
separatedness, universal closedness, and local finite type, along with its stability
under base change.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
