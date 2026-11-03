/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.IsoClass

/-!
# Hulls of isomorphism classes of ring deformations

Over a classical complete local base, the functor of isomorphism classes of
deformations of a finite type algebra with finite nonsmooth locus has a hull.
-/

@[expose] public section

open Algebra CategoryTheory Functor

noncomputable section

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end FlatAlgebraCat
