/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Inclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.CategoryTheory.Groupoid.InFunctors.Representability
public import ReasLib.CategoryTheory.Groupoid.InFunctors.Restriction

/-!
# Prorepresentable groupoids in functors

A groupoid in functors on `ArtinianLocalAlgCat Λ k` is prorepresentable when both
its object functor and its arrow functor are prorepresentable.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

namespace CategoryTheory.GroupoidInFunctors

section SourceTarget

variable {C : Type u} [Category.{v} C]

/-- The based functor over `C` induced by the source map of a groupoid in functors. -/
def sourceBasedFunctor (G : GroupoidInFunctors C) :
    BasedCategory.ofFunctor (CategoryOfElements.π G.R) ⥤ᵇ
      BasedCategory.ofFunctor (CategoryOfElements.π G.U) :=
  BasedFunctor.ofFunctor (CategoryOfElements.map G.s) (CategoryOfElements.map_π G.s)

/-- The underlying functor of `sourceBasedFunctor` is the category-of-elements map of `s`. -/
theorem sourceBasedFunctor_toFunctor (G : GroupoidInFunctors C) :
    (sourceBasedFunctor G).toFunctor = CategoryOfElements.map G.s :=
  rfl

/-- The based functor over `C` induced by the target map of a groupoid in functors. -/
def targetBasedFunctor (G : GroupoidInFunctors C) :
    BasedCategory.ofFunctor (CategoryOfElements.π G.R) ⥤ᵇ
      BasedCategory.ofFunctor (CategoryOfElements.π G.U) :=
  BasedFunctor.ofFunctor (CategoryOfElements.map G.t) (CategoryOfElements.map_π G.t)

/-- The underlying functor of `targetBasedFunctor` is the category-of-elements map of `t`. -/
theorem targetBasedFunctor_toFunctor (G : GroupoidInFunctors C) :
    (targetBasedFunctor G).toFunctor = CategoryOfElements.map G.t :=
  rfl

end SourceTarget

section Prorepresentable

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

open Limits Opposite

end

end Prorepresentable

end CategoryTheory.GroupoidInFunctors
