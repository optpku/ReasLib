/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.BigRelocalization

/-!
# Remark 73.4.14

The big and spaces-étale structure sheaves admit the canonical ringed upgrades
of relocalization, projection, and the morphisms induced by algebraic-space maps.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale

noncomputable section

universe u

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : Y ⟶ X) (g : Z ⟶ Y)

/- Remark 73.4.14: relocalization carries its canonical invertible inverse-image
structure map, making it a morphism of ringed topoi. -/

