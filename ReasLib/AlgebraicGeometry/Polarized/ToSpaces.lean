/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper
public import ReasLib.AlgebraicGeometry.Polarized

/-!
# Forgetful functor from Polarized to Spaces'_{fp, flat, proper}

A polarized pair `(X ⟶ S, L)` forgets the line bundle and is viewed as an
algebraic-space family over the terminal scheme, landing in the primed
category `Spaces'_{fp, flat, proper}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.Spaces hiding p

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
