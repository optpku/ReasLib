/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Stratum

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

#check (AlgebraicGeometry.Scheme.Modules.stratumOpen :
  {S : Scheme.{u}} → {t : ℕ} →
    (Z : Fin (t + 1) → S.IdealSheafData) → (i : Fin t) →
      (Z i.castSucc).subscheme.Opens)

#check (AlgebraicGeometry.Scheme.Modules.stratumMap :
  {S : Scheme.{u}} → {t : ℕ} →
    (Z : Fin (t + 1) → S.IdealSheafData) → (i : Fin t) →
      (AlgebraicGeometry.Scheme.Modules.stratumOpen Z i).toScheme ⟶ S)

