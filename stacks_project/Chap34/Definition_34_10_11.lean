/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.SheafCondition

@[expose] public section

open CategoryTheory

universe u v w

/- Definition 34.10.11: a contravariant set-valued functor on schemes has
the sheaf property for the `V` topology when it has the fixed-family sheaf
property for every `V` covering. -/
@[stacks 0ETL] #check
  (AlgebraicGeometry.satisfiesVSheafProperty.{u, v, w} :
    (AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v) → Prop)

