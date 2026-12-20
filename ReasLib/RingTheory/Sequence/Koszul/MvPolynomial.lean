/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.RingTheory.Sequence.Koszul.Family

/-!
# The augmented Koszul sequence on two polynomial variables

For a field `k` and `R = k[x, y]`, this module defines the terms and maps of the
augmented Koszul sequence `R ⟶ R² ⟶ R ⟶ R ⧸ (x, y)` in degrees three through zero.
The first map sends `r` to `(r * y, -r * x)`, and the second sends `(a, b)` to
`a * x + b * y`. The augmentation is the quotient by `(x, y)`, which realizes
evaluation at the origin.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory HomologicalComplex MvPolynomial
open scoped ZeroObject

namespace MvPolynomial

/-- The residue module `k[x, y] ⧸ (x, y)`. -/
abbrev quotientSpanXY (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}

/-- The map `R ⟶ R ⊕ 2` with matrix `(y; -x)`, sending `r` to `(r y, -r x)`. -/
def koszulInYNegX (k : Type u) [Field k] :
    ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) ⟶
      ModuleCat.of (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k) :=
  ModuleCat.ofHom
    (LinearMap.toSpanSingleton (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k)
      ![X 1, -X 0])

/-- The map `R ⊕ 2 ⟶ R` with matrix `(x, y)`. -/
def koszulOutXY (k : Type u) [Field k] :
    ModuleCat.of (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k) ⟶
      ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  ModuleCat.ofHom (koszulLinearForm (X : Fin 2 → MvPolynomial (Fin 2) k))

/-- The `R`-linear quotient map `R ⟶ R ⧸ (x, y)` realizing evaluation at the origin. -/
def evalAtOriginQuotient (k : Type u) [Field k] :
    ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) ⟶
      ModuleCat.of (MvPolynomial (Fin 2) k) (quotientSpanXY k) :=
  ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}))

/-- Degree-`n` term of the displayed augmented Koszul sequence on `k[x, y]`. -/
def augmentedKoszulXYTerm (k : Type u) [Field k] :
    ℕ → ModuleCat (MvPolynomial (Fin 2) k)
  | 0 => ModuleCat.of (MvPolynomial (Fin 2) k) (quotientSpanXY k)
  | 1 => ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)
  | 2 => ModuleCat.of (MvPolynomial (Fin 2) k) (Fin 2 → MvPolynomial (Fin 2) k)
  | 3 => ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)
  | _ => 0

/-- Differentials of the displayed augmented Koszul sequence on `k[x, y]`. -/
def augmentedKoszulXYDiff (k : Type u) [Field k] :
    ∀ n, augmentedKoszulXYTerm k (n + 1) ⟶ augmentedKoszulXYTerm k n
  | 0 => evalAtOriginQuotient k
  | 1 => koszulOutXY k
  | 2 => koszulInYNegX k
  | _ => 0

end MvPolynomial
