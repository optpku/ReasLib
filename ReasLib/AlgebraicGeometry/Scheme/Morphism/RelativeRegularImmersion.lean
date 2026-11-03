/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Relative regular immersions of schemes

This file defines relative quasi-regular and relative `H_1`-regular immersions
by combining absolute regularity with flatness over the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable {X S Z : Scheme.{u}} {f : X ⟶ S} {i : Z ⟶ X}

end

end AlgebraicGeometry
