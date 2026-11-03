/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme

/-!
# The category `ℱ_{𝒳, k, x₀}` and its forgetful functor to `ArtinianLocalAlgCat`

Objects are morphisms `x₀ ⟶ x` in a category fibered in groupoids over `Over S`
with `x` lying over `Spec(A)` for `A` Artinian local over `Λ`. Morphisms are
commutative triangles with reversed arrows in the total category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S))
variable (x0 : X.p.Fiber (Over.mk kToS))

section

variable {openImmersion kToS h_factor X x0}

end

section

variable {openImmersion kToS h_factor X x0}

end

end AlgebraicGeometry.GroupoidsOver.Predeformation
