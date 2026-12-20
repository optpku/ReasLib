/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Finite fibre powers and configuration opens

This file constructs the finite fibre power of a scheme morphism and its open locus on which
the coordinate points are pairwise distinct.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiberPower

variable {X Y : Scheme.{u}}

/-- The `n`-fold fibre power of `f : Y ⟶ X`, represented as the finite product of `Over.mk f`
in the slice category `Over X`. -/
noncomputable abbrev obj (f : Y ⟶ X) (n : ℕ) : Over X :=
  ∏ᶜ fun _ : Fin n ↦ Over.mk f

/-- The coordinate projection from an `n`-fold fibre power to its source scheme. -/
noncomputable def projection (f : Y ⟶ X) {n : ℕ} (i : Fin n) :
    (obj f n).left ⟶ Y :=
  (Pi.π (fun _ : Fin n ↦ Over.mk f) i).left

end AlgebraicGeometry.Scheme.Hom.FiberPower
