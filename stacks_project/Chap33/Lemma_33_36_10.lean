/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Variety

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {p : ℕ} {k : Type u} [Field k] [Fact p.Prime] [CharP k p]
variable (X : SchemeOverField k) [Variety X]

/- Lemma 33.36.10: for a variety in positive characteristic, reducedness of its Frobenius
twist, geometric reducedness, and the existence of a nonempty smooth open are equivalent; the
relative Frobenius then has the stated variety, finiteness, dominance, and degree properties. -/

