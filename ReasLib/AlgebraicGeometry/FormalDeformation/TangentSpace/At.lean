/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Localization
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential

/-!
# Tangent spaces and differentials at residue-fibre objects

The tangent space at a residue-fibre object is the tangent space of its residue slice.
Based morphisms induce differentials, which are linear under Schlessinger's condition (S2).
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor
open scoped Bicategory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type v} [Category.{w} F] [Category.{w} G]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
