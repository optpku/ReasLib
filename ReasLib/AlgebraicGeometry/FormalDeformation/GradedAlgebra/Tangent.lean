/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra.Infinitesimal
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Operations
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass

/-!
# Tangent spaces for graded algebra deformations

This module brings together the public imports for studying first-order deformations
of finite projective graded algebras. It re-exports the infinitesimal graded algebra
module, dual-number operations, and isomorphism classes in fibers of cofibered
categories. It also imports the module on the Rim–Schlessinger pullback condition
for deformations over Artinian local algebras.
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

noncomputable section

end

end FiniteProjectiveGradedAlgebraCat
