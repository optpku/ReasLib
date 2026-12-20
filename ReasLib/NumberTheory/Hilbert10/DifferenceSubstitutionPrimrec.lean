/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.DifferenceSubstitution
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeAlgebraPrimrec
public import Mathlib.Computability.Partrec

/-!
# Primitive recursion for difference substitution on polynomial codes

The semantics and arity laws use the structural substitution. The monomial recursion advances
its index at each step. An indexed right fold over `List.range` supplies that index directly,
so the primitive recursion proof can use `Primrec.list_foldr` without threading an index.

The certificates compose primitive recursive code algebra operations with `list_range`,
`list_map`, `list_getD`, `list_foldr`, and `list_flatMap`. They require neither truncated
subtraction nor a primitive recursion lemma for `zipWith`.
-/

@[expose] public section

namespace Hilbert10

namespace PolynomialCode

open Primrec

/-- Monomial difference substitution with block offset `n` and starting index `i` is the
indexed product in code order. The factor at position `j` is the difference at index `i + j`
raised to the exponent at position `j` of `es`, read with default zero. The product folds
right from the unit code. -/
theorem subUVMonomialFrom_eq_foldr (n : ℕ) : ∀ (i : ℕ) (es : MonomialCode),
    subUVMonomialFrom n i es
      = (((List.range es.length).map fun j => npow (diffVar n (i + j)) (es.getD j 0)).foldr
          mul one)
  | _, [] => by simp [subUVMonomialFrom]
  | i, e :: es => by
    have ih := subUVMonomialFrom_eq_foldr n (i + 1) es
    rw [show subUVMonomialFrom n i (e :: es)
        = mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es) from rfl, ih]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.foldr_cons, Function.comp_def]
    congr 2
    exact List.map_congr_left fun a _ => by
      rw [show i + 1 + a = i + (a + 1) from by omega]
      simp

/-- Constructing the difference of variable codes at indices `i` and `n + i` is primitive
recursive jointly in the block offset `n` and the index `i`. -/
theorem primrec_diffVar : Primrec fun q : ℕ × ℕ => diffVar q.1 q.2 := by
  have h : Primrec fun q : ℕ × ℕ => add (X q.2) (neg (X (q.1 + q.2))) :=
    Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.snd)
      (primrec_neg.comp (primrec_X.comp
        (Primrec₂.comp Primrec.nat_add Primrec.fst Primrec.snd)))
  exact h.of_eq fun q => rfl

/-- Monomial difference substitution on codes is primitive recursive jointly in the block
offset, starting index, and exponent vector. -/
theorem primrec_subUVMonomialFrom :
    Primrec fun q : (ℕ × ℕ) × MonomialCode => subUVMonomialFrom q.1.1 q.1.2 q.2 := by
  have hfactors : Primrec fun q : (ℕ × ℕ) × MonomialCode =>
      (List.range q.2.length).map fun j => npow (diffVar q.1.1 (q.1.2 + j)) (q.2.getD j 0) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
    refine Primrec₂.comp primrec₂_npow ?_ ?_
    · exact primrec_diffVar.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec₂.comp Primrec.nat_add
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    · exact Primrec₂.comp (f := fun (l : MonomialCode) (n : ℕ) => l.getD n 0)
        (Primrec.list_getD 0) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h : Primrec fun q : (ℕ × ℕ) × MonomialCode =>
      ((List.range q.2.length).map fun j =>
        npow (diffVar q.1.1 (q.1.2 + j)) (q.2.getD j 0)).foldr mul one := by
    refine Primrec.list_foldr (h := fun _ (r : PolynomialCode × PolynomialCode) => mul r.1 r.2)
      hfactors (Primrec.const one) ?_
    exact Primrec₂.comp primrec₂_mul (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact h.of_eq fun q => (subUVMonomialFrom_eq_foldr q.1.1 q.1.2 q.2).symm

/-- The two-block difference substitution on polynomial codes is primitive recursive.
For a code of arity `n`, it replaces each variable at index `i` by the difference between
the variables at indices `i` and `n + i`. -/
theorem primrec_subUV : Primrec subUV := by
  have h : Primrec fun p : PolynomialCode =>
      mk (p.terms.flatMap fun t => (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms) := by
    refine primrec_mk.comp (Primrec.list_flatMap primrec_terms ?_)
    refine primrec_terms.comp (Primrec₂.comp primrec₂_mul
      (primrec_const.comp (Primrec.fst.comp Primrec.snd)) ?_)
    exact primrec_subUVMonomialFrom.comp
      (((primrec_arity.comp Primrec.fst).pair (Primrec.const 0)).pair
        (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun p => rfl

/-- The two-block difference substitution on polynomial codes is computable. -/
theorem computable_subUV : Computable subUV := primrec_subUV.to_comp

end PolynomialCode

end Hilbert10
