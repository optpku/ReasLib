/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison
public import ReasLib.RingTheory.RingHom.TorDimension
public import stacks_project.Chap65.Definition_65_13_2_Separation
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap75.Definition_75_14_1_PerfectApproximation
public import stacks_project.Chap75.Lemma_75_20_4_BaseChange

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AffineSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom.TorIndependence

/-! # Affine spectra and derived internal-Hom base change

Typed compatibility checks for the shared affine-spectrum morphism and the legacy
strong-monoidal interface to the internal-Hom base-change construction.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalClosed CategoryTheory.Functor

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

#check (specMap : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
  ofOver (Over.mk (Spec.map φ)) ⟶ ofOver (Over.mk (𝟙 (Spec A))))

#check (specMap_eq : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
  specMap φ = ofOverHomMk (Spec.map φ) (Category.comp_id (Spec.map φ)))

end AlgebraicGeometry.AlgebraicSpace.Hom

namespace AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.InternalHom

section

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end

end AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.InternalHom

