/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Quasi-affine morphisms and locality on the target

This module re-exports the definition of a quasi-affine morphism, for which
the inverse image of each affine open in the target is a quasi-affine
scheme. It also makes the fpqc topology and categorical tools for local
morphism properties available.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.QuasiAffineHom

end AlgebraicGeometry.QuasiAffineHom
