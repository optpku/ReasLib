/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.LinearAlgebra.ExteriorPower.FormWedge
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Sections of scheme modules on affine opens

The canonical chart from the spectrum of the coordinate ring of an affine
open has that open as its image. The isomorphism `pullbackSectionsIso`
identifies the sections of a scheme module on the open with the global
sections of its pullback to the chart, using the comparison between
restriction and pullback along the open immersion.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace AlgebraicGeometry.Scheme.Modules.Affine

variable {Y : Scheme.{u}} (U : Y.affineOpens) (M : Y.Modules)

/-- The image of the whole affine spectrum is exactly its specified open,
so restriction identifies local sections without an arbitrary-open tensor law. -/
theorem chart_image_top :
    (@Scheme.Hom.opensFunctor _ _ U.property.fromSpec
      (IsAffineOpen.isOpenImmersion_fromSpec U.property)).obj ⊤ = U.1 := by
  apply TopologicalSpace.Opens.ext
  change U.property.fromSpec '' Set.univ = (U.1 : Set Y)
  rw [Set.image_univ, U.property.range_fromSpec]

/-- Local sections on an affine open are canonically global sections of
the actual pullback to its spectrum. This uses restriction/pullback adjunction
and the chart's image equality, not an asserted bijection of arbitrary maps. -/
noncomputable def pullbackSectionsIso :
    (M.presheaf.obj (op U.1)) ≅
      (((Scheme.Modules.pullback U.property.fromSpec).obj M).presheaf.obj (op ⊤)) := by
  letI : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  exact M.presheaf.mapIso (eqToIso (chart_image_top U)).op ≪≫
    (M.restrictAppIso U.property.fromSpec ⊤).symm ≪≫
      ((Scheme.Modules.toPresheaf _).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M)).app (op ⊤)

end AlgebraicGeometry.Scheme.Modules.Affine

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules.Affine

variable {Y : Scheme.{u}} (U : Y.affineOpens) (M N : Y.Modules)

end AlgebraicGeometry.Scheme.Modules.Affine
