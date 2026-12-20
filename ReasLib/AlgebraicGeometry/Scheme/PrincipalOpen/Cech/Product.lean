/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Product
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison

/-!
# Product-indexed principal-open Cech complexes

This module provides the functorial product-indexed Cech complex for a finite family of
principal opens, its totalization and canonical augmentation, and the union of the opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex₂
  LocalizedModule.Away TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalOpenCech

variable {A : Type u} [CommRing A] {r : ℕ}

/-- A module map induces the coordinatewise map between the tuple-indexed products of
principal localizations in Cech degree `p`. -/
noncomputable def termMap (f : Fin r → A) {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) (p : ℕ) :
    Cech.Product.term f M p ⟶ Cech.Product.term f N p :=
  ModuleCat.ofHom (LinearMap.piMap fun i ↦
    LocalizedModule.Away.map (Cech.Product.denominator f i) g.hom)

/-- The image in `Γ(Spec(A), O)` of a function cutting out a principal open. -/
abbrev globalSection (f : Fin r → A) (i : Fin r) :
    RingedSpace.globalSectionsRing (Spec (CommRingCat.of A)).toRingedSpace :=
  (ΓSpecIso (CommRingCat.of A)).inv.hom (f i)

/-- The union of the principal opens `D(f i)` in `Spec(A)`. -/
abbrev openSubset (f : Fin r → A) : (Spec (CommRingCat.of A)).Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (f i)

end AlgebraicGeometry.Scheme.PrincipalOpenCech
