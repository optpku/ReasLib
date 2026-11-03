/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.OpenImmersion

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

/-- The open coborder factor of an immersion, as a morphism over `S`. -/
noncomputable abbrev coborderOpen
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [IsImmersion f.left] :
    Over.mk (f.left.coborderRange.ι ≫ Y.hom) ⟶ Over.mk Y.hom :=
  overHom (f.left.coborderRange.ι ≫ Y.hom) Y.hom f.left.coborderRange.ι rfl

end AlgebraicGeometry.BivariantClass
