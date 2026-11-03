/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.BivariantClass.RegularImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.Commutation
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct.Cap
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Over

/-!
# Intersection products of Chow classes over a locally Dedekind base

The intersection product `α · β = Δ!(α × β)` on total Chow
homology of schemes locally of finite type over a smooth scheme `X` over a
locally Dedekind base, together with associativity after the fiber-product
associator.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Dedekind

-- Visibility justification: the assembly uses the private finite-sum implementation
-- without adding that implementation to the public mathematical interface.

/-- The canonical associator `(Y ×_X Z) ×_X W ≅ Y ×_X (Z ×_X W)`. -/
@[expose] noncomputable def fiberProductAssociator {S : Scheme.{u}} {X Y Z W : Over S}
    (fY : Y ⟶ X) (fZ : Z ⟶ X) (fW : W ⟶ X) :
    pullback (pullback.fst fY fZ ≫ fY) fW ≅
      pullback fY (pullback.fst fZ fW ≫ fZ) :=
  pullback.congrHom
      (pullback.condition :
        pullback.fst fY fZ ≫ fY = pullback.snd fY fZ ≫ fZ)
      (rfl : fW = fW) ≪≫
    pullbackAssoc fY fZ fZ fW

end AlgebraicGeometry.ChowGroup.Dedekind
