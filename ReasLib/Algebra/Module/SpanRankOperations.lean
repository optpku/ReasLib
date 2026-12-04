/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.SpanRankOperations

/-!
# Span rank under base change

This module reexports Mathlib's results on the minimum size of a generating
set. Extending scalars cannot increase span rank. Over a local ring, the
minimum number of generators of a finitely generated module equals the
dimension after tensoring with the residue field. Applied to the maximal
ideal of a Noetherian local ring, this gives the dimension of the cotangent
space.
-/

@[expose] public section

open TensorProduct

universe u v w

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

end IsLocalRing
