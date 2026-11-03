/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberBetti
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle

@[expose] public section

/-!
# The vector-bundle locus of a perfect derived module

The degreewise fiber-Betti pattern defines the canonical open on which a perfect derived
module is a finite locally free module of fixed rank placed in one degree.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsPerfect

variable {X : Scheme.{u}} {E : RingedSpace.ModuleDerived X.toRingedSpace}

end AlgebraicGeometry.Scheme.ModuleDerived.IsPerfect
