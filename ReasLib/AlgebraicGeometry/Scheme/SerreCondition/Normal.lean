/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition
public import ReasLib.RingTheory.Normal.Serre

/-!
# Normal Schemes and Serre's Criterion

This file relates normality of locally Noetherian schemes to the scheme-level and stalkwise
forms of Serre's conditions.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
