/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothCategory
public import ReasLib.CategoryTheory.Groupoid.Quotient

/-!
# Smoothness of groupoids and their quotient morphisms

A groupoid in functors on `ArtinianLocalAlgCat Λ k` is smooth exactly when
its source map, its target map, or its canonical quotient morphism is smooth.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
