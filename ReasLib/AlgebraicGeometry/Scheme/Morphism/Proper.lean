/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.CommSq

/-!
# Proper morphisms of schemes

This module reexports the theory of proper morphisms of schemes and the categorical
API for commutative squares. Proper morphisms are separated, universally closed, and
locally of finite type. The reexported theory includes stability under composition
and base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsProper

end AlgebraicGeometry.IsProper
