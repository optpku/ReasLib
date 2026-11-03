/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Trace
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Scalar-linear trace on Ext

Internal Hom, the identity section, and evaluation contraction define a scalar-linear trace
with values in Ext from the tensor unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace.Module.Trace

variable (R : Type v) [CommRing R] {X : RingedSpace.{u}}
    [linear : Linear R X.Modules] [HasExt X.Modules]

end AlgebraicGeometry.RingedSpace.Module.Trace
