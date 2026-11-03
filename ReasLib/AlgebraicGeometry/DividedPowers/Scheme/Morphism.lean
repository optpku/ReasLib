/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.DividedPowers.Scheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Pullbacks

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

@[expose] public section

universe u

namespace DividedPowerScheme

/-- The morphism induced on the closed subschemes defined by the divided-power ideals. -/
noncomputable def Hom.zeroFiberMap {X Y : DividedPowerScheme.{u}} (f : Hom X Y) :
    X.ideal.subscheme ⟶ Y.ideal.subscheme :=
  Scheme.IdealSheafData.subschemeMap X.ideal Y.ideal f.base
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr f.ideal_compatible)

/-- The zero-fibre morphism commutes with the canonical closed-subscheme immersions. -/
lemma Hom.zeroFiberMap_comm {X Y : DividedPowerScheme.{u}} (f : Hom X Y) :
    f.zeroFiberMap ≫ Y.ideal.subschemeι = X.ideal.subschemeι ≫ f.base := by
  exact Scheme.IdealSheafData.subschemeMap_subschemeι X.ideal Y.ideal f.base
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr f.ideal_compatible)

namespace IsPullback

end IsPullback

end DividedPowerScheme
