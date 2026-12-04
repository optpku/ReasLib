/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Affine and quasi-separated morphisms

This module re-exports Mathlib's affine and quasi-separated morphism APIs. Affineness
is expressed by the affineness of inverse images of affine opens, and quasi-separatedness
by quasi-compactness of the diagonal. Over an affine target, quasi-separatedness of the
morphism is equivalent to quasi-separatedness of the source scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
