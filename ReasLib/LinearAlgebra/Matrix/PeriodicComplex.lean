/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.Quotient
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

noncomputable section

universe u

open CategoryTheory HomologicalComplex

namespace Matrix

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The period-two differential on the free module over the principal quotient,
using `B` in even degrees and `A` in odd degrees. -/
def periodicDiff (A B : Matrix (Fin n) (Fin n) R) (f : R) (i : ℤ) :
    ModuleCat.of (R ⧸ Ideal.span {f}) (Fin n → R ⧸ Ideal.span {f}) ⟶
      ModuleCat.of (R ⧸ Ideal.span {f}) (Fin n → R ⧸ Ideal.span {f}) :=
  ModuleCat.ofHom (toLinQuotient (if Even i then B else A) f)

end Matrix
