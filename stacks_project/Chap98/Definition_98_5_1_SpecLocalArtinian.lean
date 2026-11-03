/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local

/-! Spectra of local Artinian rings and their characterizations. -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

#check (AlgebraicGeometry.IsSpecLocalArtinian :
  ∀ (X : Scheme.{u}),
    Prop)

