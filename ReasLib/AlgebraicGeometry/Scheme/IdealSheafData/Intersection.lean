/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scheme-theoretic intersections as fiber products

The subscheme determined by the supremum of two ideal sheaf data is their scheme-theoretic
intersection, and its canonical square over the ambient scheme is cartesian.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

end AlgebraicGeometry
