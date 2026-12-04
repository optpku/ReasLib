/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section

/-!
# Imports for operations with dual numbers

This module re-exports algebra structures on products and results about pullbacks of local
rings. It also exposes the section of the dual-number projection in Artinian local algebras,
given by the inclusion of constant coefficients.
-/

@[expose] public section

open CategoryTheory Functor
open ArtinianLocalAlgCat
open TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)

namespace ArtinianLocalAlgCat

noncomputable section

end

end ArtinianLocalAlgCat
