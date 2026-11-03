/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Compactness over a field for finite-type scheme morphisms

This leaf exposes the topological compactness consequence of the project-level finite-type
condition over an affine field spectrum.  It is kept separate from the finite-type definition so
that geometric applications can import the consequence without importing unrelated operations.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
