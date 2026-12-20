/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Pair

/-!
# The exact row associated to the visible-power eta pair

The pair map `(1, d)` is the kernel of the complementary map `(d, -1)`.  Restricting the latter
to its range gives a canonical short exact row whose splitting is controlled by projectivity of
that range.
@stack 0F7W
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CochainComplex.BerthelotOgus.Nat.Pair

variable {A : Type u} [CommRing A]

/-- The target `f^n K^(n+1)` of the complementary map `(d, -1)`. -/
def deltaTarget (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :
    Submodule A (K.X (n + 1)) :=
  principalIdeal (f ^ n) • (⊤ : Submodule A (K.X (n + 1)))

end CochainComplex.BerthelotOgus.Nat.Pair
