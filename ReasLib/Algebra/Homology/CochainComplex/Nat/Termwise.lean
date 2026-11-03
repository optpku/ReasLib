/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise

/-!
# Termwise properties under extension of nonnegative complexes

Extension by zero from `ℕ` to `ℤ` preserves termwise finite freeness.  The instance is global
because this extension and the zero objects outside the image are canonical.
@stack 064Q
-/

@[expose] public section

universe u v

namespace CochainComplex.Nat

variable {R : Type u} [Ring R]

end CochainComplex.Nat
