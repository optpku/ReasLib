/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Gysin
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations

/-!
# Cycle-level actions of relative cycles

This file records cartesian-square-indexed operations on cycle groups, compatible with
proper pushforward, flat pullback, and trivial-restriction Gysin, together with the
action associated to a relative cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme (Modules)
open AlgebraicGeometry.Scheme.Modules hiding pullback
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- The fibre product of `f : X ⟶ Y` along `g : Y' ⟶ Y`, as a scheme over `S`. -/
noncomputable abbrev pullbackOver
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) {Y' : Over S} (g : Y' ⟶ Y) :
    Over S :=
  Over.mk (pullback.snd f.left g.left ≫ Y'.hom)

/-- The second projection of the fibre product `Y' ×_Y X` as a morphism over `S`. -/
noncomputable def pullbackOverSnd
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) {Y' : Over S} (g : Y' ⟶ Y) :
    pullbackOver f g ⟶ Y' :=
  Over.homMk (pullback.snd f.left g.left)

end AlgebraicGeometry.RelativeCycle
