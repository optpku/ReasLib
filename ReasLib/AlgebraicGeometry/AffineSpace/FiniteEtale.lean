/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Affine space and finite and étale morphisms

This module reexports affine spaces over schemes, their coordinate functions, and
the construction of morphisms into affine space from global sections. It also
reexports the definitions of finite and étale morphisms of schemes and their
stability under composition and base change.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AffineSpace

end AlgebraicGeometry.AffineSpace
