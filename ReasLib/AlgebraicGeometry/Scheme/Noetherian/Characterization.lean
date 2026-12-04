/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Affine-cover criteria for Noetherian schemes

This module re-exports Mathlib's theory of locally Noetherian and Noetherian
schemes. A scheme is locally Noetherian if it admits an affine open cover
whose section rings are Noetherian. It is Noetherian if it admits a finite
such cover. The imported theory also gives quasi-separatedness in the
locally Noetherian case and topological Noetherianity in the Noetherian case.

## References

* Robin Hartshorne, *Algebraic Geometry*, Chapter II, §3, cited by Mathlib for
  the affine-cover criterion for locally Noetherian schemes.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
