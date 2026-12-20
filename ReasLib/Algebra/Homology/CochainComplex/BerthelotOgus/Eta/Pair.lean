/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Reduction
public import ReasLib.LinearAlgebra.ProductRange

/-!
# The pair map of the nonnegative Berthelot-Ogus eta complex

For a nonnegative cochain complex, the degree-`n` eta term maps by `(1, d)` to the product of the
visible power submodules `f^n K^n` and `f^(n+1) K^(n+1)`.  This file owns that map and its reduction
modulo `(f)`.  The integer-indexed divided-differential coordinate version lives in `Eta.Int.Pair`.
@stack 0F7Z
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Nat.Pair

variable {A : Type u} [CommRing A]

/-- The visible power submodule `f^n K^n`. -/
abbrev powerSubmodule (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :
    Submodule A (K.X n) :=
  principalIdeal (f ^ n) • (⊤ : Submodule A (K.X n))

/-- The visible next-degree power submodule `f^(n+1) K^(n+1)`. -/
abbrev nextPowerSubmodule (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :
    Submodule A (K.X (n + 1)) :=
  principalIdeal (f ^ (n + 1)) • (⊤ : Submodule A (K.X (n + 1)))

end CochainComplex.BerthelotOgus.Nat.Pair

namespace CochainComplex.BerthelotOgus.Nat.Reduction.Pair

open CochainComplex.BerthelotOgus.Nat.Pair

variable {A : Type u} [CommRing A]

/-- The first visible power submodule reduced modulo `(f)`. -/
abbrev powerQuotient
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :=
  powerSubmodule f K n ⧸
    principalIdeal f • (⊤ : Submodule A (powerSubmodule f K n))

/-- The next visible power submodule reduced modulo `(f)`. -/
abbrev nextPowerQuotient
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :=
  nextPowerSubmodule f K n ⧸
    principalIdeal f • (⊤ : Submodule A (nextPowerSubmodule f K n))

end CochainComplex.BerthelotOgus.Nat.Reduction.Pair
