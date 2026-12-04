/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Basic.Complex.Basic

/-!
# Projective lines and underlying maps of schemes

This module re-exports the construction of the standard projective line,
its structure morphism and its affine charts. It also exposes Mathlib's
theory of properties of the underlying maps of scheme morphisms, including
surjectivity, along with the basic theory of complex numbers.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.ProjectiveLine

end AlgebraicGeometry.ProjectiveLine
