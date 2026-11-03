/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Map
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Projection
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Bundled predeformation categories and residue transport

Predeformation categories are bundled as categories cofibered in groupoids.
A morphism of groupoid fibrations induces a morphism of predeformation categories,
including transport along an isomorphism of the chosen residue objects.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (X : GroupoidsOver S) (x0 : X.p.Fiber (Over.mk kToS))

section MapAlong

variable {X Y : GroupoidsOver S} (φ : X ⟶ Y)
variable {x0 : X.p.Fiber (Over.mk kToS)} {y0 : Y.p.Fiber (Over.mk kToS)}

end MapAlong

end AlgebraicGeometry.GroupoidsOver.Predeformation
