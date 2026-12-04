/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.AffineStratification

/-!
# Affine stratifications and Krull dimension

This module re-exports finite affine stratifications, whose reduced strata and canonical
immersions are affine. Their length is the Krull dimension of the finite index order, and
the affine stratification number is the least attainable length for a nonempty quasi-compact,
quasi-separated scheme. The module also exposes the theory of Noetherian schemes and
topological Krull dimension.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteAffineStratification

end AlgebraicGeometry.Scheme.FiniteAffineStratification
