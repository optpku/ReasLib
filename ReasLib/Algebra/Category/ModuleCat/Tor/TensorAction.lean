/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Tensor-Product Algebra Action on `Tor`

@stack 08HW

For commutative `R`-algebras `A` and `B`, functoriality of `Tor` in its two
arguments gives commuting actions of `A` and `B` on `Tor_n^R(A, B)`.  This
leaf combines them into the canonical `A ⊗[R] B`-module used by flat
base-change statements.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Tor.TensorAction

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- The underlying `R`-module of `Tor_n^R(A, B)`. -/
abbrev underlying (n : ℕ) : ModuleCat R :=
  ((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).obj (ModuleCat.of R B)

/-- Multiplication by `a : A` on the first argument induces an endomorphism of
`Tor_n^R(A, B)`. -/
noncomputable def leftScalar (n : ℕ) (a : A) :
    Module.End R (underlying (R := R) (A := A) (B := B) n) :=
  (((CategoryTheory.Tor (ModuleCat R) n).map
    (ModuleCat.ofHom ((Algebra.lmul R A) a))).app (ModuleCat.of R B)).hom

/-- Multiplication by `b : B` on the second argument induces an endomorphism
of `Tor_n^R(A, B)`. -/
noncomputable def rightScalar (n : ℕ) (b : B) :
    Module.End R (underlying (R := R) (A := A) (B := B) n) :=
  (((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).map
    (ModuleCat.ofHom ((Algebra.lmul R B) b))).hom

end CategoryTheory.ModuleCat.Tor.TensorAction
