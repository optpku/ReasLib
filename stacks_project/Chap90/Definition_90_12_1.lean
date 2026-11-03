/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
import StacksCheckRecall

/-!
# Tangent space of a predeformation category

The tangent space of a predeformation category is the set of isomorphism classes of objects
in the fibre over the dual numbers.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

/- Definition 90.12.1: the tangent space `T F` of a predeformation category `F` is the set of
isomorphism classes of objects in the fibre category `F(DualNumber k)`. -/

