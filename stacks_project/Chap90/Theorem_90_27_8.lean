/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Presentations
import StacksCheckRecall

/-!
# Minimal smooth prorepresentable presentations

Smooth and minimal smooth prorepresentable presentations are characterized by
the deformation-category property and finite-dimensional tangent and
infinitesimal automorphism spaces. Normalized presentations imply these
conditions, and are equivalent under separability over the residue image.
Minimal presenting groupoids are unique up to isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open Functor
open ArtinianLocalAlgCat
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Theorem 90.27.8: for a category cofibered in groupoids over
`ArtinianLocalAlgCat Λ k`, consider (1) existence of a normalized smooth
prorepresentable presentation, (2) existence of a smooth prorepresentable
presentation, (3) existence of a minimal smooth prorepresentable presentation,
and (4) the deformation-category property with finite-dimensional tangent and
infinitesimal automorphism spaces. Conditions (2), (3), and (4) are equivalent
and follow from (1). If `k` is separable over `Algebra.residueImage Λ k`, all
four conditions are equivalent. Minimal presenting groupoids are unique up to
isomorphism. -/

end CategoryTheory.GroupoidInFunctors
