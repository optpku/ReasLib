/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.CotangentComplex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Functoriality

/-!
# Cotangent complex of a scheme over a ring

For a ring `Λ` and a scheme `X` over `Spec Λ`, this module owns the constant sheaf
`underline{Λ}` on the Zariski site of `X`, the algebra map `underline{Λ} ⟶ 𝒪_X`,
the sheaf-level cotangent `L_{𝒪_X / underline{Λ}}`, and the canonical identification
with `L_{X / Spec Λ}` in `D(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.RingedSpace.Hom
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open TopCat.Sheaf
open TopologicalSpace
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Cotangent

/-- The constant sheaf `underline{Λ}` on the Zariski opens of a scheme. -/
def constRingSheaf (Λ : CommRingCat.{u}) (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat.{u}).obj Λ

/-- `constRingSheaf` is the constant sheaf with value `Λ`. -/
theorem constRingSheaf_eq (Λ : CommRingCat.{u}) (X : Scheme.{u}) :
    constRingSheaf Λ X =
      (constantSheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat.{u}).obj Λ :=
  rfl

/-- Inverse image `p⁻¹ 𝒪_{Spec Λ}` along the structure morphism `X ↘ Spec Λ`. -/
def inverseImageRingSheaf (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)] :
    Sheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat.{u} :=
  (pullback CommRingCat.{u} (X ↘ Spec Λ).toShHom.hom.base).obj (Spec Λ).sheaf

/-- The inverse-image ring sheaf is the pullback of the structure sheaf of `Spec Λ`. -/
theorem inverseImageRingSheaf_eq (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)] :
    inverseImageRingSheaf Λ X =
      (pullback CommRingCat.{u} (X ↘ Spec Λ).toShHom.hom.base).obj (Spec Λ).sheaf :=
  rfl

/-- Component of the constant-to-inverse-image presheaf map at an open `U`. -/
def constToInverseImagePresheafApp (Λ : CommRingCat.{u}) (X : Scheme.{u})
    [X.Over (Spec Λ)] (U : (TopologicalSpace.Opens X.toTopCat)ᵒᵖ) :
    ((Functor.const (TopologicalSpace.Opens X.toTopCat)ᵒᵖ).obj Λ).obj U ⟶
      (inverseImageRingSheaf Λ X).obj.obj U :=
  (Scheme.ΓSpecIso Λ).inv ≫
    (((pullbackPushforwardAdjunction CommRingCat.{u}
            (X ↘ Spec Λ).toShHom.hom.base).unit.app (Spec Λ).sheaf).hom.app (op ⊤) ≫
      (inverseImageRingSheaf Λ X).obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op)

/-- The component of the presheaf map is the canonical map induced by global sections on `Spec Λ` and restriction. -/
theorem constToInverseImagePresheafApp_eq (Λ : CommRingCat.{u}) (X : Scheme.{u})
    [X.Over (Spec Λ)] (U : (TopologicalSpace.Opens X.toTopCat)ᵒᵖ) :
    constToInverseImagePresheafApp Λ X U =
      (Scheme.ΓSpecIso Λ).inv ≫
        (((pullbackPushforwardAdjunction CommRingCat.{u}
                (X ↘ Spec Λ).toShHom.hom.base).unit.app (Spec Λ).sheaf).hom.app (op ⊤) ≫
          (inverseImageRingSheaf Λ X).obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op) :=
  rfl

/-- Component of the constant-to-structure map at an open, after the sheafification unit,
via the structure morphism on global sections. -/
def constToStructurePresheafApp (Λ : CommRingCat.{u}) (X : Scheme.{u})
    [X.Over (Spec Λ)] (U : (TopologicalSpace.Opens X.toTopCat)ᵒᵖ) :
    ((Functor.const (TopologicalSpace.Opens X.toTopCat)ᵒᵖ).obj Λ).obj U ⟶ X.sheaf.obj.obj U :=
  (Scheme.ΓSpecIso Λ).inv ≫
    (X ↘ Spec Λ).appTop ≫ X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op

/-- The component of the presheaf map to the structure sheaf is induced by the structure morphism on global sections and restriction. -/
theorem constToStructurePresheafApp_eq (Λ : CommRingCat.{u}) (X : Scheme.{u})
    [X.Over (Spec Λ)] (U : (TopologicalSpace.Opens X.toTopCat)ᵒᵖ) :
    constToStructurePresheafApp Λ X U =
      (Scheme.ΓSpecIso Λ).inv ≫
        (X ↘ Spec Λ).appTop ≫ X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op :=
  rfl

end AlgebraicGeometry.Scheme.Cotangent
