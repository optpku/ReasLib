/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.Projectivization

/-!
# Affineness of projectivization

The canonical projectivization of punctured affine space is an affine morphism.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace

variable (A : Type u) [CommRing A] (n : ℕ)

end AlgebraicGeometry.PuncturedAffineSpace
