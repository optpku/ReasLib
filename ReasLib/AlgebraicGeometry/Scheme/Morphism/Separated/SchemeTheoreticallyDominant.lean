/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Separated and scheme-theoretically dominant morphisms

This module re-exports Mathlib's theory of separated morphisms, whose diagonals are
closed immersions, and scheme-theoretically dominant morphisms, whose kernel ideal
sheaves vanish. The latter theory includes the equivalence with dominance for
quasi-compact morphisms to reduced targets and preservation of scheme-theoretic
dominance under flat base change for quasi-compact morphisms.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

end AlgebraicGeometry

end
