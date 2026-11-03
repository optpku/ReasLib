/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Surjective morphisms and affine opens

This file records the scheme-theoretic consequence of a surjective image being contained in an
affine open of its target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Surjective

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

end AlgebraicGeometry.Surjective
