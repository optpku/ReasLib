/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.FourSquares
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeAlgebraPrimrec
public import Mathlib.Computability.Partrec

/-!
# Primitive recursion for the four-square transformation

The transformation introduces four fresh variables per original variable. It adds a
squared constraint for each original variable, requiring it to equal the sum of the
four corresponding squares. This module proves that the sum-of-squares codes, the
constraint codes, and the full transformation are primitive recursive. In particular,
the transformation gives a computable map on polynomial codes.
-/

public section

namespace Hilbert10
namespace PolynomialCode

open Primrec

/-- Given the original arity `n` and the variable index `i`, constructing the sum of the
squares of the variables at indices `n + 4 * i` through `n + 4 * i + 3` is primitive recursive
jointly in `n` and `i`. -/
theorem primrec_fourSq : Primrec fun q : ℕ × ℕ => fourSq q.1 q.2 := by
  have hbase : Primrec fun q : ℕ × ℕ => q.1 + 4 * q.2 :=
    Primrec₂.comp Primrec.nat_add Primrec.fst
      (Primrec₂.comp Primrec.nat_mul (Primrec.const 4) Primrec.snd)
  have hoff : ∀ c : ℕ, Primrec fun q : ℕ × ℕ => q.1 + 4 * q.2 + c := fun c =>
    Primrec₂.comp Primrec.nat_add hbase (Primrec.const c)
  have h : Primrec fun q : ℕ × ℕ =>
      add (add (npow (X (q.1 + 4 * q.2)) 2) (npow (X (q.1 + 4 * q.2 + 1)) 2))
        (add (npow (X (q.1 + 4 * q.2 + 2)) 2) (npow (X (q.1 + 4 * q.2 + 3)) 2)) :=
    Primrec₂.comp primrec₂_add
      (Primrec₂.comp primrec₂_add (primrec_npow_X hbase) (primrec_npow_X (hoff 1)))
      (Primrec₂.comp primrec₂_add (primrec_npow_X (hoff 2)) (primrec_npow_X (hoff 3)))
  exact h.of_eq fun q => rfl

/-- Constructing the square of the difference between variable `i` and its four-square
witness sum is primitive recursive jointly in the original arity and `i`. -/
theorem primrec_fourSqConstraint :
    Primrec fun q : ℕ × ℕ => fourSqConstraint q.1 q.2 := by
  have h : Primrec fun q : ℕ × ℕ => npow (add (X q.2) (neg (fourSq q.1 q.2))) 2 :=
    Primrec₂.comp primrec₂_npow
      (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.snd)
        (primrec_neg.comp primrec_fourSq))
      (Primrec.const 2)
  exact h.of_eq fun q => rfl

/-- The four-square transformation on polynomial codes is primitive recursive. It adds to the
square of the original code one squared four-square constraint per variable in its presentation
arity. -/
theorem primrec_fourSquares : Primrec fourSquares := by
  have hconstraints : Primrec fun p : PolynomialCode =>
      (List.range p.arity).map fun i => fourSqConstraint p.arity i := by
    refine Primrec.list_map (Primrec.list_range.comp primrec_arity) ?_
    exact primrec_fourSqConstraint.comp ((primrec_arity.comp Primrec.fst).pair Primrec.snd)
  have hfold : Primrec fun p : PolynomialCode =>
      (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero) := by
    refine Primrec.list_foldr (h := fun _ (r : PolynomialCode × PolynomialCode) => add r.1 r.2)
      hconstraints (Primrec.const zero) ?_
    exact Primrec₂.comp primrec₂_add (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Primrec fun p : PolynomialCode =>
      add (npow p 2)
        (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero) :=
    Primrec₂.comp primrec₂_add
      (Primrec₂.comp primrec₂_npow Primrec.id (Primrec.const 2)) hfold
  exact h.of_eq fun p => rfl

/-- The four-square transformation is computable on polynomial codes. -/
theorem computable_fourSquares : Computable fourSquares := primrec_fourSquares.to_comp

end PolynomialCode
end Hilbert10
