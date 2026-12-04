/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousDerivations
public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.RingTheory.DualNumber.Derivation

/-!
# Infinitesimal deformations of graded algebras

This module re-exports the category of finite projective graded algebras over Artinian
local bases, together with categorical endomorphisms and the tangent-space construction
for deformation functors. It also brings together homogeneous derivations, the
description of derivations using dual numbers, and the constant-coefficient section
of the dual-number projection to the residue field.
-/

@[expose] public section

open CategoryTheory Functor
open ArtinianLocalAlgCat
open TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)

open GradedAlgebra

namespace FiniteProjectiveGradedAlgebraCat

end FiniteProjectiveGradedAlgebraCat
