/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Composition of affine morphisms

The composite of two affine morphisms of schemes is affine. Over an affine open of
the final target, the inverse image under the second morphism is affine, and so is
its inverse image under the first morphism. The theorem `isAffineHom_comp` exposes
Mathlib's composition instance as a named result.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The composite of affine morphisms of schemes is affine. -/
theorem isAffineHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsAffineHom f] [IsAffineHom g] : IsAffineHom (f ≫ g) := by
  infer_instance

end AlgebraicGeometry
