/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Dimension.Stalk
public import ReasLib.RingTheory.Normal.RegularLocal

/-!
# Normal and regular schemes

This file relates regularity and normality for schemes through their local rings, including the
regularity of locally Noetherian normal schemes of dimension at most one.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme

end
