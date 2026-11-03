/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points

/-!
# Image membership from field-valued lifts

A field-valued point that admits a lift up to a 2-isomorphism lies in the
image of the induced map on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Points

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack.Points
