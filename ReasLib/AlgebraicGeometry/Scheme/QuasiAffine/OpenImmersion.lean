/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Open immersions and quasi-affine schemes

This module re-exports Mathlib's quasi-affine scheme API. A quasi-affine scheme
has a canonical open immersion into the spectrum of its global sections.
The immersion criterion in the imported API also shows that a quasi-compact
open subscheme of a quasi-affine scheme is quasi-affine.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
