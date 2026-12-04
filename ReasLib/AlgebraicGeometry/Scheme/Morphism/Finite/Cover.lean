/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite morphisms and affine open covers

This module re-exports the theory of finite morphisms of schemes. Finiteness can be checked on an
affine open cover of the target by verifying that each inverse image is affine and its coordinate
ring is a finite module over the coordinate ring of the target open. The import also provides
stability under composition and base change.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry
