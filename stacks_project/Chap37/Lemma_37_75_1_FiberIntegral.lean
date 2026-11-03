/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberIntegral

/-!
# Fibre-integral compatibility bridge

This module re-exports the reusable fibre-integral definition and its pointwise
finite-sum formula under the historical chapter import path.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

#check (AlgebraicGeometry.Scheme.Hom.fiberIntegral :
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Filter.TendstoCofinite (fun x : X ↦ f x) → (X → ℤ) → Y → ℤ)

end AlgebraicGeometry.Scheme.Hom
