/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
import ReasLib.RingTheory.KrullDimension.Relative.QuasiFinite

/-!
# Affine space, quasi-finiteness, and fibre dimension

This module re-exports affine space, quasi-finite morphisms, and local fibre dimension
for use in Noether normalization. The fibre dimension at a source point is computed
as the local topological Krull dimension at the corresponding point of the
scheme-theoretic fibre.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
