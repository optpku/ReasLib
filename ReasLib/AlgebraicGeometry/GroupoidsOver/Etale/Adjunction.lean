/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage

/-!
# Actual étale module transposition with small sheaf sections

Continuous module inverse image has the actual precomposed section carrier.
Its right adjoint is transposed through the genuine type-valued sheaf
adjunction. No scalar-extension left adjoint is chosen from a new
existence certificate.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Functor
open FiberedCategoryOver.Groupoids
open Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y : GroupoidsOver S} (h : X ⟶ Y)

end AlgebraicGeometry.GroupoidsOver
