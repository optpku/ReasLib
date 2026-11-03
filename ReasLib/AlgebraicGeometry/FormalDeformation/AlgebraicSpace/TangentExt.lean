/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.DualNumber.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.IsoClass
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Automorphisms
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.ExtZero

/-! # Infinitesimal automorphisms and tangent classes of algebraic spaces via cotangent extensions -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Functor Limits
open Functor.Fiber
open ArtinianLocalAlgCat
open AlgebraicGeometry.AlgebraicSpace.Thickening
open AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
open TrivSqZeroExt
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt DualNumber

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatAlgebraicSpaceCat

variable (X : AlgebraicSpace (Spec (CommRingCat.of k)))

end FlatAlgebraicSpaceCat
