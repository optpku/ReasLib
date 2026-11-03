/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange

/-!
# Base change for pushed-forward Čech complexes

Pushed-forward Čech complexes associated to finite affine open covers commute with scheme base
change and represent the bounded-below derived pushforward after base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenCoverCech

variable {X S S' : Scheme.{u}} {ι : Type u}

end AlgebraicGeometry.Scheme.OpenCoverCech
