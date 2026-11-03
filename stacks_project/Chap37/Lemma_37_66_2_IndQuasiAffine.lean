/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IndQuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.IndQuasiAffine.Basic

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

#check (AlgebraicGeometry.Scheme.IsIndQuasiAffine :
  AlgebraicGeometry.Scheme.{u} → Prop)

#check (AlgebraicGeometry.Scheme.Hom.IsQuasiAffineOnCompactOpens :
  ∀ {X Y : AlgebraicGeometry.Scheme.{u}}, (X ⟶ Y) → Prop)

#check (@AlgebraicGeometry.IndQuasiAffineHom :
  CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u})

