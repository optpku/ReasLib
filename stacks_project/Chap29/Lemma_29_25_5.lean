/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Transitivity

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  (ℱ : X.Modules) [ℱ.IsQuasicoherent] (x : X)

/- Lemma 29.25.5: Pointwise relative flatness of a quasi-coherent module is transitive along a
morphism that is flat at the intermediate image. -/

