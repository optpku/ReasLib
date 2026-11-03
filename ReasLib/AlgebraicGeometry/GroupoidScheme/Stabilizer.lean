/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer

/-!
# Stabilizer groups of groupoid schemes

This module equips the diagonal pullback stabilizer of a groupoid scheme with its canonical
group-object structure.
-/

@[expose] public section

open CategoryTheory Limits
open CartesianMonoidalCategory MonoidalCategory MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
