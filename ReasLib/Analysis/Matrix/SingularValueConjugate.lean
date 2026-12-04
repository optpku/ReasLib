/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.RectangularSVD
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry
public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.List.GetD

/-!
# Fenchel conjugates of singular-value functions

For an extended-real-valued function invariant under permutations and sign
changes, composing with the ordered singular-value vector defines a
function on real rectangular matrices. Its Fenchel conjugate under the
Frobenius pairing is the vector Fenchel conjugate evaluated at the ordered
singular values of the dual matrix. Von Neumann's trace inequality gives
the upper bound, and matrices with aligned singular bases give the reverse
bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

public section

open InnerProductSpace
open scoped Matrix Function Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- For an absolutely permutation-symmetric extended-real-valued function `f`, the Fenchel
conjugate of its singular-value lift, evaluated through the Frobenius Riesz map, is the
vector Fenchel conjugate of `f` evaluated at the ordered singular values through dot-product
duality. -/
theorem matrix_spectral_conjugate_formula
    (f : (Fin (min m n) → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f) :
    (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
      conjugate_function (f ∘ singular_value_function)
        ↑(toDualMap ℝ (Matrix (Fin m) (Fin n) ℝ) Y)) =
      fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        conjugate_function f
          (dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) := by
  ext Y
  rw [conjugate_function_apply, conjugate_function_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro z ⟨X, rfl⟩
    -- Use the Frobenius/trace pairing and von Neumann's inequality, then insert `σ(X)` as a
    -- vector witness on the right-hand conjugate.
    calc
      ((((↑(toDualMap ℝ (Matrix (Fin m) (Fin n) ℝ) Y) : Module.Dual ℝ (Matrix (Fin m) (Fin n) ℝ)) X : ℝ) : EReal) - f (singular_value_function X))
        = ((Matrix.trace (Xᵀ * Y) : ℝ) : EReal) - f (singular_value_function X) := by
            rw [Matrix.frobenius_toDualMap_apply]
      _ ≤
          ((dotProduct (singular_value_function X) (singular_value_function Y) : ℝ) : EReal) -
            f (singular_value_function X) := by
              have hvn :
                  (((Matrix.trace (Xᵀ * Y) : ℝ) : EReal)) ≤
                    (((dotProduct (singular_value_function X)
                        (singular_value_function Y) : ℝ) : EReal)) := by
                exact_mod_cast von_neumann_trace_inequality X Y
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                add_le_add_left hvn (-f (singular_value_function X))
      _ ≤ sSup (Set.range fun x : Fin (min m n) → ℝ ↦
            (((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) x : ℝ) : EReal) -
              f x) := by
            simpa [dotProductEquiv, dotProduct_comm] using
              (le_sSup (Set.mem_range_self (singular_value_function X)) :
                ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y))
                    (singular_value_function X) : ℝ) : EReal) -
                    f (singular_value_function X)) ≤
                  sSup (Set.range fun x : Fin (min m n) → ℝ ↦
                    (((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) x : ℝ) :
                      EReal) - f x))
  · refine sSup_le ?_
    rintro z ⟨x, rfl⟩
    obtain ⟨U, V, hY⟩ :=
      Matrix.exists_orthogonal_svd Y
    let xCanon : Fin (min m n) → ℝ :=
      Function.descendingRearrangement (fun i ↦ |x i|)
    let Z : Matrix (Fin m) (Fin n) ℝ := Matrix.orthogonalRectangularDiagonal U V xCanon
    have hxCanon_eq :
        xCanon = Function.descendingRearrangement (fun i ↦ |x i|) := by
      rfl
    have hxCanon_nonneg : ∀ i, 0 ≤ xCanon i := by
      intro i
      -- Each coordinate of the sorted absolute-value profile is nonnegative.
      rw [show xCanon i = Function.descendingRearrangement (fun j ↦ |x j|) i by rfl]
      rw [Function.descendingRearrangement_apply]
      let L := (List.ofFn fun j : Fin (min m n) ↦ |x j|).mergeSort (· ≥ ·)
      have hiL : i.1 < L.length := by
        simpa [L] using i.2
      rw [show L.getD i 0 = L.get ⟨i.1, hiL⟩ by
        simpa [L] using (List.getD_eq_get L 0 ⟨i.1, hiL⟩)]
      have hmem_sorted : L.get ⟨i.1, hiL⟩ ∈ L := List.get_mem L ⟨i.1, hiL⟩
      have hmem_original : L.get ⟨i.1, hiL⟩ ∈ List.ofFn (fun j : Fin (min m n) ↦ |x j|) := by
        exact (List.mem_mergeSort).1 hmem_sorted
      rcases (List.mem_ofFn).1 hmem_original with ⟨j, hj⟩
      simpa [L, hj] using abs_nonneg (x j)
    have hxCanon_antitone : Antitone xCanon := by
      -- The canonical witness is the decreasing rearrangement `|x|↓`.
      rw [hxCanon_eq]
      exact Function.descendingRearrangement_antitone (fun i ↦ |x i|)
    have hdot_abs :
        dotProduct x (singular_value_function Y) ≤
          dotProduct (fun i ↦ |x i|) (singular_value_function Y) := by
      -- Taking absolute values can only increase the pairing against the nonnegative vector `σ(Y)`.
      rw [dotProduct, dotProduct]
      refine Finset.sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_right (le_abs_self (x i)) (singular_value_function_nonneg Y i)
    have hdot_sort :
        dotProduct (fun i ↦ |x i|) (singular_value_function Y) ≤
          dotProduct xCanon (singular_value_function Y) := by
      -- Sorting the absolute values improves the pairing against the decreasing target `σ(Y)`.
      rw [hxCanon_eq]
      exact Function.dotProduct_le_descendingRearrangement
        (fun i ↦ |x i|) (singular_value_function Y) (singular_value_function_antitone Y)
    have hsort :
        ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) x : ℝ) : EReal) - f x) ≤
          ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) xCanon : ℝ) : EReal) -
            f xCanon) := by
      have hdot :
          dotProduct x (singular_value_function Y) ≤
            dotProduct xCanon (singular_value_function Y) :=
        le_trans hdot_abs hdot_sort
      have hdotE :
          ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) x : ℝ) : EReal)) ≤
            ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) xCanon : ℝ) :
                EReal)) := by
        simpa [dotProductEquiv, dotProduct_comm] using hdot
      -- The linear term improves under `|x|↓`, while `f` is unchanged by absolute permutation
      -- symmetry.
      rw [show f x = f xCanon by
        simpa [xCanon] using! hf.map_eq_abs_descendingRearrangement x]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        add_le_add_left hdotE (-f xCanon)
    have htrace :
        Matrix.trace (Zᵀ * Y) = dotProduct xCanon (singular_value_function Y) := by
      -- Pair the canonical witness matrix with the ordered singular-value decomposition of `Y`.
      simpa [Z] using
        Matrix.trace_orthogonalRectangularDiagonal_pair
          U V Y hY xCanon hxCanon_nonneg hxCanon_antitone
    have hspec :
        singular_value_function Z = xCanon := by
      -- The witness matrix has singular-value profile exactly `|x|↓`.
      simpa [Z] using
        Matrix.singularValues_orthogonalRectangularDiagonal
          U V xCanon hxCanon_nonneg hxCanon_antitone
    have hpair :
        ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) xCanon : ℝ) : EReal)) =
          (((↑(toDualMap ℝ (Matrix (Fin m) (Fin n) ℝ) Y) : Module.Dual ℝ (Matrix (Fin m) (Fin n) ℝ)) Z : ℝ) : EReal) := by
      rw [Matrix.frobenius_toDualMap_apply Z Y, htrace]
      simp [dotProductEquiv, dotProduct_comm]
    -- Realize the sorted absolute-value witness by a matrix sharing the singular bases of `Y`.
    calc
      ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) x : ℝ) : EReal) - f x)
        ≤ ((((dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) xCanon : ℝ) :
              EReal) - f xCanon) := hsort
      _ = (((↑(toDualMap ℝ (Matrix (Fin m) (Fin n) ℝ) Y) : Module.Dual ℝ (Matrix (Fin m) (Fin n) ℝ)) Z : ℝ) : EReal) -
            f (singular_value_function Z) := by
              rw [hpair, ← hspec]
      _ ≤ sSup (Set.range fun X : Matrix (Fin m) (Fin n) ℝ ↦
            ((((↑(toDualMap ℝ (Matrix (Fin m) (Fin n) ℝ) Y) : Module.Dual ℝ (Matrix (Fin m) (Fin n) ℝ)) X : ℝ) : EReal) -
              f (singular_value_function X))) := by
            exact le_sSup (Set.mem_range_self Z)
