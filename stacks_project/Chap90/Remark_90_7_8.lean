/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompletionFunctoriality
import StacksCheckRecall

/-!
# Completion as a 2-functor on categories cofibered in groupoids

Completion preserves complete local bases and acts stagewise on objects, morphisms,
functors, and vertical natural transformations.
-/

@[expose] public section

open CategoryTheory CofiberedCategoryOver.Groupoids
open scoped BasedFunctor Bicategory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Remark 90.7.8: completion sends `(R, ξₙ, fₙ)` to `(R, φ.obj ξₙ, φ.map fₙ)`
under a based functor `φ`, sends `(a₀, aₙ)` to `(a₀, φ.map aₙ)`, and sends a
vertical transformation `t` to the transformation with identity base map and
stage components `t.app ξₙ`. These actions assemble into a strict 2-functor. -/

