/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Morphism imports for separated finite-type schemes

This module re-exports the category of separated finite-type schemes over a
Noetherian base and the theory of finite-type morphisms. The latter describes
finite type by quasi-compactness and local finite type, and provides a
pointwise condition using affine neighborhoods.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

end AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
