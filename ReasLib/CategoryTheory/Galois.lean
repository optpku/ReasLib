/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Galois.Decomposition

/-!
# Connected components in Galois categories

This module re-exports Mathlib's decomposition of objects in a Galois category
as finite coproducts of connected objects. The exported results identify the
connected component containing a given fiber element up to isomorphism and show
that the fiber of each object can be described by evaluation at a point of a
Galois object.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open Limits

namespace PreGaloisCategory

end PreGaloisCategory

end CategoryTheory

end
