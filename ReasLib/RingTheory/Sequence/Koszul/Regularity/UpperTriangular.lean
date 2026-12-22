/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Data.Fin.Triangle
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Torsion
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.Sequence.Koszul.Family
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# Universal upper-triangular changes of a finite family

The universal upper-triangular coefficient matrix has invertible diagonal entries.  It gives a
faithfully flat smooth base change on which a proper Koszul-regular family becomes regular.

@stack 068Q
-/

@[expose] public section

noncomputable section

universe u

open MvPolynomial

namespace RingTheory.Sequence.UpperTriangular

add_to_stacks 068Q "upper-triangular matrix indices" Fin.UpperTriangle

/-- The polynomial algebra in the upper-triangular entries, localized at the product of the
diagonal variables. -/
@[stacks 068Q "universal upper-triangular base-change ring"]
abbrev Ring (R : Type u) [CommRing R] (n : ℕ) :=
  Localization.Away
    (∏ i : Fin n, (X ⟨(i, i), le_rfl⟩ : MvPolynomial (Fin.UpperTriangle n) R))

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The universal upper-triangular matrix over `Ring R n`. -/
@[stacks 068Q "universal upper-triangular matrix"]
noncomputable def matrix : Matrix (Fin n) (Fin n) (Ring R n) :=
  Matrix.of fun i j ↦
    if hij : i ≤ j then
      algebraMap (MvPolynomial (Fin.UpperTriangle n) R) (Ring R n) (X ⟨(i, j), hij⟩)
    else 0

/-- The family obtained by multiplying `f` by the universal upper-triangular matrix. -/
@[stacks 068Q "universal upper-triangular family"]
noncomputable def family (f : Fin n → R) : Fin n → Ring R n :=
  Matrix.mulVec (matrix (R := R) (n := n))
    (fun j ↦ algebraMap R (Ring R n) (f j))

end RingTheory.Sequence.UpperTriangular

namespace RingTheory.Sequence.IsKoszulRegularSequence

open UpperTriangular

variable {R : Type u} [CommRing R] {n : ℕ} {f : Fin n → R}

end RingTheory.Sequence.IsKoszulRegularSequence
