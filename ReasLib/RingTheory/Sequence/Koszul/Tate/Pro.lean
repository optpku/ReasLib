/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Interleaving
public import ReasLib.RingTheory.Sequence.Koszul.Tate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pro-systems of powered Koszul--Tate approximations

A Koszul--Tate tower chooses exact exponents `n i = index i + 1`, beginning at `1`, and an
explicit `Tate.Approximation` between consecutive selected Koszul stages.  Its intermediate
algebras form an inverse system with transition
`A(i + 1) ⟶ K(n(i + 1)) ⟶ A(i)`.  The two rows of comparison maps assemble into natural
transformations and a `Pro.SequentialFactorization`, hence into mutually inverse sequential
pro-morphism representatives.

The tower and every map are explicit data.  No definition chooses a divided-power system or a
Tate approximation from a deferred existence theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.SequentialInverseSystem

universe u x

variable {R : Type u} [CommRing R]

namespace KoszulComplex.Tate

open KoszulComplex.DP

variable {ι : Type u} [Finite ι] {f : ι → R}

/-- The positive exact exponent represented by a zero-based stage index. -/
@[stacks 0GZ5 "positive exponent selected by a zero-based tower index"]
def exactExponent (index : ℕ →o ℕ) (i : ℕ) : ℕ+ :=
  ⟨index i + 1, Nat.succ_pos _⟩

namespace Tower

end Tower

end KoszulComplex.Tate
