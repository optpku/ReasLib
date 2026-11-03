/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite

/-!
# Quasi-finiteness over a codimension-zero point

For a locally finite type morphism of algebraic spaces, the fibre over a
codimension-zero point of the target consists of codimension-zero points of the
source if and only if the morphism is quasi-finite at every point of that
fibre, equivalently at every codimension-zero point of the fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
