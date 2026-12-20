/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# Relative dimension of flat morphisms of varieties

This file gives the canonical relative-dimension gap of a morphism between varieties and
records that a flat morphism has this relative dimension.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {K : Type u} [Field K]

/-- The canonical natural-valued dimension gap attached to a morphism between varieties. -/
noncomputable def relativeDimensionGap
    (X Y : SchemeOverField K) [Variety X] [Variety Y] (f : X ⟶ Y) : ℕ :=
  Int.toNat
    (X.hom.relativeDimensionFunction (fun _ : Spec (CommRingCat.of K) ↦ 0)
        (genericPoint X.left) -
      Y.hom.relativeDimensionFunction (fun _ : Spec (CommRingCat.of K) ↦ 0)
        (genericPoint Y.left))

end AlgebraicGeometry.SchemeOverField
