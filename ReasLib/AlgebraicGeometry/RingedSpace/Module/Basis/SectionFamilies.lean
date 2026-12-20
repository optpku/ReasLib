/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Basis.Algebraic.SectionFamilies

/-!
# Module-linear two-basis section families on ringed spaces

This module adds the module-linearity condition and extension theorem for the generic
`TopCat.Presheaf.BasisPushforwardHomFamily` associated to a morphism of ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.BasisPushforwardHomFamily

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
variable {BX : Set (Opens X)} {BY : Set (Opens Y)}
variable (ℱ : X.Modules)
variable (𝒢 : Y.Modules)

/-- A two-basis section family is linear over `𝒪_Y(V)` through the structure-sheaf map induced
by `f` and restriction from `f⁻¹(V)` to `U`. -/
def IsLinear
    {ℱ : X.Modules} {𝒢 : Y.Modules}
    (η : TopCat.Presheaf.BasisPushforwardHomFamily f.hom.base BX BY
      ((SheafOfModules.toSheaf (RingedSpace.ringCatSheaf Y)).obj 𝒢).obj
      ((SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X)).obj ℱ).obj) : Prop :=
  ∀ (U : BasisOpen BX) (V : BasisOpen BY)
    (hUV : U.obj ≤ (Opens.map f.hom.base).obj V.obj)
    (r : (RingedSpace.ringCatSheaf Y).obj.obj (op V.obj))
    (s : 𝒢.val.presheaf.obj (op V.obj)),
    (η.app U V hUV : 𝒢.val.presheaf.obj (op V.obj) → ℱ.val.presheaf.obj (op U.obj))
        (r • s) =
      ((ℱ.val.obj (op U.obj)).smul
        (((RingedSpace.Hom.toRingCatSheafHom f).hom.app (op V.obj) ≫
          (RingedSpace.ringCatSheaf X).obj.map (homOfLE hUV).op) r)).asHom
        (η.app U V hUV s)

/-- A compatible two-basis family equipped with its module-linearity condition.

The underlying section-family data remains the generic
`TopCat.Presheaf.BasisPushforwardHomFamily`; this subtype is the module-specific layer needed
for the equivalence with morphisms of module sheaves. -/
abbrev LinearFamily
    {ℱ : X.Modules} {𝒢 : Y.Modules} :=
  {η : TopCat.Presheaf.BasisPushforwardHomFamily f.hom.base BX BY
      ((SheafOfModules.toSheaf (RingedSpace.ringCatSheaf Y)).obj 𝒢).obj
      ((SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X)).obj ℱ).obj //
    IsLinear f η}

/- Proof strategy: both sides are sections of `ℱ` over `f⁻¹(V)`; by the sheaf condition it
suffices to compare restrictions to basis opens `U ⊆ f⁻¹(W)` for basis opens `W ⊆ V`, where
`TopCat.Presheaf.BasisPushforwardHomFamily.toHom_app` reduces the claim to `η.property`. -/

end AlgebraicGeometry.RingedSpace.Module.BasisPushforwardHomFamily
