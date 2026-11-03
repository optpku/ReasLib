/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion

/-!
# Sections of morphisms of algebraic spaces

A section of a morphism of algebraic spaces is representable, locally of finite type,
locally quasi-finite, separated, and a monomorphism. Separation properties of the
morphism imply immersion and quasi-compactness properties of its section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
