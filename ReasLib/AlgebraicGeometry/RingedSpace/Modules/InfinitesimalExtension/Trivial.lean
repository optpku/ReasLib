/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.UnderlyingSheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Trivialization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal

/-!
# Trivial infinitesimal extensions along a chosen trivialization

On a first-order thickening with a chosen left inverse, a mixed-scalar infinitesimal map
`c` determines an `𝒪_{X'}`-module structure on the objectwise product of `i_* ℱ` and
`i_* 𝒦`, using the algebra splitting `π_* 𝒪_{X'} ≅ 𝒪_X ⊕ ℐ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ConcreteCategory CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X X' : RingedSpace.{u}}
variable {i : X ⟶ X'} [IsFirstOrderThickening i]

-- The exposed scalar-coordinate construction must retain access to its private transport
-- implementation without adding that implementation to the public mathematical API.

/-- Objectwise sections of the underlying abelian sheaf of the trivial extension. -/
def trivialSection (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    (U : (Opens X'.carrier)ᵒᵖ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (((i _*).obj F).val.obj U × ((i _*).obj K).val.obj U)

/-- Restriction of a pair of sections of `i_* ℱ` and `i_* 𝒦`. -/
def trivialRestriction (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    {U V : (Opens X'.carrier)ᵒᵖ} (rho : U ⟶ V) (m : trivialSection i F K U) :
    trivialSection i F K V :=
  (((i _*).obj F).val.map rho m.1, ((i _*).obj K).val.map rho m.2)

/-- Restriction of the trivial-extension sections preserves zero. -/
theorem trivialRestriction_zero (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    {U V : (Opens X'.carrier)ᵒᵖ} (rho : U ⟶ V) :
    trivialRestriction i F K rho (0 : trivialSection i F K U) = (0 : trivialSection i F K V) :=
  by
    exact Prod.ext
      (map_zero (((i _*).obj F).val.map rho).hom)
      (map_zero (((i _*).obj K).val.map rho).hom)

/-- Restriction of the trivial-extension sections preserves addition. -/
theorem trivialRestriction_add (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    {U V : (Opens X'.carrier)ᵒᵖ} (rho : U ⟶ V) (m n : trivialSection i F K U) :
    trivialRestriction i F K rho (m + n) =
      trivialRestriction i F K rho m + trivialRestriction i F K rho n := by
  exact Prod.ext
    (map_add (((i _*).obj F).val.map rho).hom m.1 n.1)
    (map_add (((i _*).obj K).val.map rho).hom m.2 n.2)

/-- Restriction along an identity morphism is the identity. -/
theorem trivialRestriction_id (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    (U : (Opens X'.carrier)ᵒᵖ) :
    AddCommGrpCat.ofHom
      { toFun := trivialRestriction i F K (𝟙 U)
        map_zero' := trivialRestriction_zero i F K (𝟙 U)
        map_add' := trivialRestriction_add i F K (𝟙 U) } =
      𝟙 (trivialSection i F K U) := by
  ext m
  simp [trivialRestriction]

/-- Restriction along a composite morphism is the composite restriction. -/
theorem trivialRestriction_comp (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules)
    {U V W : (Opens X'.carrier)ᵒᵖ} (rho : U ⟶ V) (sigma : V ⟶ W) :
    AddCommGrpCat.ofHom
      { toFun := trivialRestriction i F K (rho ≫ sigma)
        map_zero' := trivialRestriction_zero i F K (rho ≫ sigma)
        map_add' := trivialRestriction_add i F K (rho ≫ sigma) } =
      AddCommGrpCat.ofHom
        { toFun := trivialRestriction i F K rho
          map_zero' := trivialRestriction_zero i F K rho
          map_add' := trivialRestriction_add i F K rho } ≫
      AddCommGrpCat.ofHom
        { toFun := trivialRestriction i F K sigma
          map_zero' := trivialRestriction_zero i F K sigma
          map_add' := trivialRestriction_add i F K sigma } := by
  ext m
  simp [trivialRestriction]

/-- The abelian presheaf of objectwise products of sections of `i_* ℱ` and `i_* 𝒦`. -/
def trivialAbelianPresheaf (i : X ⟶ X') [IsFirstOrderThickening i] (F K : X.Modules) :
    (Opens X'.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := trivialSection i F K U
  map rho := AddCommGrpCat.ofHom
    { toFun := trivialRestriction i F K rho
      map_zero' := trivialRestriction_zero i F K rho
      map_add' := trivialRestriction_add i F K rho }
  map_id U := trivialRestriction_id i F K U
  map_comp rho sigma := trivialRestriction_comp i F K rho sigma

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
