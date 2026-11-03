/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Point blowup towers

This file records an infinite tower of blowups at compatible closed points,
without including any arc which realizes that tower.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry.Scheme

namespace PointBlowupTower

namespace Lift

end Lift

end PointBlowupTower

end AlgebraicGeometry.Scheme
