/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PrincipalOpen.Cech.Product
public import ReasLib.AlgebraicTopology.Cech.OrderedIndex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
public import ReasLib.Topology.Presheaf.Cech.Coordinates

/-!
# Strict alternating principal-open Cech complexes

This module provides the strictly indexed alternating Cech complex of a module sheaf on an
affine scheme, together with its totalization and augmentation from sections on the covered open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex₂
  RingedSpace.Module.Derived.Sections TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalOpenCech

variable {A : Type u} [CommRing A] {r : ℕ}

namespace Alternating

/-- The affine ringed space on which the principal-open alternating Cech complex is formed. -/
abbrev affineRingedSpace (A : Type u) [CommRing A] : RingedSpace.{u} :=
  (Spec (CommRingCat.of A)).toRingedSpace

/-- The intersection of the principal opens selected by a strictly increasing Cech tuple. -/
abbrev intersectionOpen (f : Fin r → A) {p : ℕ}
    (σ : OrderedCechIndex (Fin r) p) :
    TopologicalSpace.Opens (affineRingedSpace A).carrier :=
  TopCat.Presheaf.Cech.intersection (fun i ↦ PrimeSpectrum.basicOpen (f i)) σ

/-- Sections on one strictly indexed principal-open intersection, regarded as modules over
`Γ(Spec(A), 𝒪)`. -/
abbrev sectionModule (f : Fin r → A) (F : (affineRingedSpace A).Modules)
    {p : ℕ} (σ : OrderedCechIndex (Fin r) p) :
    ModuleCat (RingedSpace.globalSectionsRing (affineRingedSpace A)) :=
  (OverGlobal.functor (affineRingedSpace A) (intersectionOpen f σ)).obj F

/-- Degree `p` of the strict principal-open alternating Cech complex. -/
abbrev term (f : Fin r → A) (F : (affineRingedSpace A).Modules) (p : ℕ) :
    ModuleCat (RingedSpace.globalSectionsRing (affineRingedSpace A)) :=
  ∏ᶜ fun σ : OrderedCechIndex (Fin r) p ↦ sectionModule f F σ

/-- A map of module sheaves acts coordinatewise on strict alternating Cech terms. -/
noncomputable def termMap (f : Fin r → A) {F G : (affineRingedSpace A).Modules}
    (g : F ⟶ G) (p : ℕ) : term f F p ⟶ term f G p :=
  Limits.Pi.map fun σ ↦
    (OverGlobal.functor (affineRingedSpace A) (intersectionOpen f σ)).map g

/-- Sections on the union of the principal opens, viewed over the affine global-section ring. -/
abbrev sectionsOnUnion (f : Fin r → A) :
    (affineRingedSpace A).Modules ⥤
      ModuleCat (RingedSpace.globalSectionsRing (affineRingedSpace A)) :=
  OverGlobal.functor (affineRingedSpace A) (openSubset f)

end Alternating

end AlgebraicGeometry.Scheme.PrincipalOpenCech
