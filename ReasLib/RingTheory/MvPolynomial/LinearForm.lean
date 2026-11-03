/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Regular.Basic
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Torsion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular multivariable linear forms

A finite family with injective coordinatewise multiplication determines a regular linear form in
the corresponding multivariable polynomial ring.

@stack 068P
-/

@[expose] public section

noncomputable section

universe u

open scoped BigOperators

namespace MvPolynomial

variable {R : Type u} [CommRing R] {n : ℕ}

end MvPolynomial
