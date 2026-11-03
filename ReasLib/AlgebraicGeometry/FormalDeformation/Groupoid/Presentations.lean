/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import ReasLib.Algebra.Algebra.ResidueImage
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Presentation
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Rigidity
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Minimal and normalized smooth prorepresentable presentations

Minimal smooth prorepresentable presentations exist exactly for deformation
categories with finite-dimensional tangent and infinitesimal automorphism
spaces, and are unique up to isomorphism. Normalized presentations imply these
conditions, with a converse when the residue field is separable over the image
of the base ring.
-/

@[expose] public section

open CategoryTheory
open Functor
open ArtinianLocalAlgCat
open scoped BasedFunctor

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
