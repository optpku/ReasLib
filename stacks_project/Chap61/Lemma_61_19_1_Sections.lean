/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleSections

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology (Type (u + 1))]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z),
  ∀ P : Z.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback f).op.HasLeftKanExtension P]

