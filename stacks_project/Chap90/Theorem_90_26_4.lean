/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Presentation
import StacksCheckRecall

/-!
# Presentations of deformation categories

A category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` admits a presentation
by a smooth prorepresentable groupoid in functors if and only if it is a deformation
category whose tangent space and infinitesimal automorphism space are finite-dimensional
over `k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open Functor
open ArtinianLocalAlgCat
open scoped Bicategory BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Theorem 90.26.4: a category cofibered in groupoids admits a smooth
prorepresentable presentation exactly when it is a deformation category and its
tangent and infinitesimal automorphism spaces are finite-dimensional. -/

-- A smooth prorepresentable presentation implies the deformation-category condition.

-- A presented deformation category has finite-dimensional tangent space.

-- A presented deformation category has finite-dimensional infinitesimal automorphisms.

-- The three conditions suffice for the existence of the specified presentation.

end CategoryTheory.GroupoidInFunctors
