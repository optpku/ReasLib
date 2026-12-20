/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.BlockDesign
public import ReasLib.Optimization.IntegerProgramming.ZeroOne

/-!
# A binary linear formulation of block designs

The incidence matrix has prescribed row and column sums. Each pair of distinct
rows has a prescribed dot product, counting the blocks that contain both points.
Binary auxiliary entries linearize the product of the two incidence entries in
each column. The resulting system is feasible exactly when a binary incidence
matrix with the given block design parameters exists.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 9.
-/

open scoped BigOperators

@[expose] public section

open ReasLib.Optimization.IntegerProgramming

namespace BlockDesign

/-- The strict row pairs `(i, i')` with `i < i'`, used to index the auxiliary variables attached
to distinct rows. -/
abbrev StrictRowPair (v : ℕ) := { p : Fin v × Fin v // p.1 < p.2 }

namespace StrictRowPair

/-- The first row in a strict row pair. -/
abbrev fst {v : ℕ} (p : StrictRowPair v) : Fin v :=
  p.1.1

/-- The second row in a strict row pair. -/
abbrev snd {v : ℕ} (p : StrictRowPair v) : Fin v :=
  p.1.2

/-- The two rows in a strict row pair are distinct. -/
theorem fst_ne_snd {v : ℕ} (p : StrictRowPair v) :
    p.fst ≠ p.snd :=
  Fin.ne_of_lt p.2

end StrictRowPair

/-- The pure `0,1` linear formulation for block design parameters uses real binary entries `x i j`
and real binary auxiliaries `y p j` for strict row pairs. The constraints prescribe row sums `r`,
column sums `k`, and sums `λ` of the linearized products `x p.fst j * x p.snd j`. -/
def ZeroOneLinearFeasible
    (v b r k lam : ℕ) : Prop :=
  ∃ x : Matrix (Fin v) (Fin b) ℝ,
    ∃ y : StrictRowPair v → Fin b → ℝ,
      is_zero_one_family (fun ij : Fin v × Fin b ↦ x ij.1 ij.2) ∧
        is_zero_one_family (fun pj : StrictRowPair v × Fin b ↦ y pj.1 pj.2) ∧
          (∀ i, ∑ j, x i j = r) ∧
            (∀ j, ∑ i, x i j = k) ∧
              (∀ p, ∑ j, y p j = lam) ∧
                (∀ p j, y p j ≤ x p.fst j) ∧
                  (∀ p j, y p j ≤ x p.snd j) ∧
                    ∀ p j, x p.fst j + x p.snd j - 1 ≤ y p j

/-- Expanding the pure `0,1` formulation recovers its binary matrix variables, binary auxiliary
variables, row and column equations, and the standard linearization inequalities. -/
theorem zeroOneLinearFeasible_iff
    {v b r k lam : ℕ} :
    ZeroOneLinearFeasible v b r k lam ↔
      ∃ x : Matrix (Fin v) (Fin b) ℝ,
        ∃ y : StrictRowPair v → Fin b → ℝ,
          is_zero_one_family (fun ij : Fin v × Fin b ↦ x ij.1 ij.2) ∧
            is_zero_one_family (fun pj : StrictRowPair v × Fin b ↦ y pj.1 pj.2) ∧
              (∀ i, ∑ j, x i j = r) ∧
                (∀ j, ∑ i, x i j = k) ∧
                  (∀ p, ∑ j, y p j = lam) ∧
                    (∀ p j, y p j ≤ x p.fst j) ∧
                      (∀ p j, y p j ≤ x p.snd j) ∧
                        ∀ p j, x p.fst j + x p.snd j - 1 ≤ y p j :=
  Iff.rfl

/-- If binary auxiliaries satisfy the product linearization bounds and sum to `λ` for each
strict row pair, the corresponding rows of the binary real matrix have dot product `λ`. -/
theorem strictRowPair_dotProduct_eq
    {v b lam : ℕ}
    {x : Matrix (Fin v) (Fin b) ℝ}
    {y : StrictRowPair v → Fin b → ℝ}
    (hx : is_zero_one_family (fun ij : Fin v × Fin b ↦ x ij.1 ij.2))
    (hy : is_zero_one_family (fun pj : StrictRowPair v × Fin b ↦ y pj.1 pj.2))
    (hpair : ∀ p, ∑ j, y p j = lam)
    (hy_le_fst : ∀ p j, y p j ≤ x p.fst j)
    (hy_le_snd : ∀ p j, y p j ≤ x p.snd j)
    (hlower : ∀ p j, x p.fst j + x p.snd j - 1 ≤ y p j) :
    ∀ p : StrictRowPair v, dotProduct (x p.fst) (x p.snd) = lam := by
  intro p
  -- Each auxiliary coordinate coincides with the corresponding row-entry product.
  calc
    dotProduct (x p.fst) (x p.snd) = ∑ j, x p.fst j * x p.snd j := by
      simp [dotProduct]
    _ = ∑ j, y p j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      symm
      exact eq_mul_of_zeroOne_linearization
        (is_zero_one_family.apply hx (p.fst, j))
        (is_zero_one_family.apply hx (p.snd, j))
        (is_zero_one_family.apply hy (p, j))
        (hy_le_fst p j)
        (hy_le_snd p j)
        (hlower p j)
    _ = lam := hpair p

/-- A binary natural `v × b` matrix with row sum `r`, column sum `k`, and dot product `λ` between
distinct rows exists exactly when the pure `0,1` linear system with auxiliary variables for
the pairwise row products is feasible. -/
theorem exists_hasParameters_iff_zeroOneLinearFeasible
    (v b r k lam : ℕ) :
    (∃ A : Matrix (Fin v) (Fin b) ℕ, Matrix.HasBlockDesignParameters A r k lam) ↔
      ZeroOneLinearFeasible v b r k lam := by
  constructor
  · rintro ⟨A, hA⟩
    let x : Matrix (Fin v) (Fin b) ℝ := fun i j ↦ A i j
    let y : StrictRowPair v → Fin b → ℝ := fun p j ↦ x p.fst j * x p.snd j
    have hxBinary : is_zero_one_family (fun ij : Fin v × Fin b ↦ x ij.1 ij.2) := by
      apply is_zero_one_family_iff.mpr
      intro ij
      -- Casting the natural `0/1` entries preserves the binary condition in `ℝ`.
      rcases is_zero_one_family.apply hA.entries ij with h0 | h1
      · left
        simp [x, h0]
      · right
        simp [x, h1]
    have hyBinary : is_zero_one_family
        (fun pj : StrictRowPair v × Fin b ↦ y pj.1 pj.2) := by
      apply is_zero_one_family_iff.mpr
      intro pj
      -- The auxiliary variables are products of binary coordinates, hence still binary.
      exact (zeroOne_mul_linearization
        (is_zero_one_family.apply hxBinary (pj.1.fst, pj.2))
        (is_zero_one_family.apply hxBinary (pj.1.snd, pj.2))).1
    refine ⟨x, y, hxBinary, hyBinary, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      -- Row sums transport along the natural-to-real cast.
      simpa [x, Nat.cast_sum] using
        congrArg (fun n : ℕ ↦ (n : ℝ)) (hA.row_sum i)
    · intro j
      -- Column sums transport along the natural-to-real cast in the same way.
      simpa [x, Nat.cast_sum] using
        congrArg (fun n : ℕ ↦ (n : ℝ)) (hA.col_sum j)
    · intro p
      -- The pairwise row-product sum is the casted row dot product.
      calc
        ∑ j, y p j = dotProduct (x p.fst) (x p.snd) := by
          simp [y, dotProduct]
        _ = ((dotProduct (A p.fst) (A p.snd) : ℕ) : ℝ) := by
          symm
          simp [x, dotProduct, Nat.cast_sum, Nat.cast_mul]
        _ = lam := by
          simpa using congrArg (fun n : ℕ ↦ (n : ℝ))
            (hA.row_dotProduct p.fst_ne_snd)
    · intro p j
      -- The standard linearization inequalities come from the scalar `0/1` product lemma.
      exact (zeroOne_mul_linearization
        (is_zero_one_family.apply hxBinary (p.fst, j))
        (is_zero_one_family.apply hxBinary (p.snd, j))).2.1
    · intro p j
      exact (zeroOne_mul_linearization
        (is_zero_one_family.apply hxBinary (p.fst, j))
        (is_zero_one_family.apply hxBinary (p.snd, j))).2.2.1
    · intro p j
      exact (zeroOne_mul_linearization
        (is_zero_one_family.apply hxBinary (p.fst, j))
        (is_zero_one_family.apply hxBinary (p.snd, j))).2.2.2
  · rintro ⟨x, y, hxBinary, hyBinary, hrow, hcol, hpair, hy_le_fst, hy_le_snd, hlower⟩
    let A : Matrix (Fin v) (Fin b) ℕ := fun i j ↦ if x i j = 0 then 0 else 1
    have hAentry : ∀ i j, (((A i j : ℕ) : ℝ) = x i j) := by
      intro i j
      -- Reconstructing a natural entry and casting it back gives the original real entry.
      simpa [A] using
        natCast_ite_zero_one_eq_of_zeroOne (is_zero_one_family.apply hxBinary (i, j))
    have hDotCast : ∀ i i', (((dotProduct (A i) (A i') : ℕ) : ℝ) = dotProduct (x i) (x i')) := by
      intro i i'
      -- Expanding the dot product once lets us rewrite every factor by the cast-back lemma.
      calc
        (((dotProduct (A i) (A i') : ℕ) : ℝ)) =
            ∑ j, (((A i j : ℕ) : ℝ) * ((A i' j : ℕ) : ℝ)) := by
              simp [dotProduct, Nat.cast_sum]
        _ = ∑ j, x i j * x i' j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [hAentry i j, hAentry i' j]
        _ = dotProduct (x i) (x i') := by
          simp [dotProduct]
    refine ⟨A, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply is_zero_one_family_iff.mpr
      intro ij
      -- The reconstructed natural matrix is manifestly binary.
      by_cases hzero : x ij.1 ij.2 = 0
      · left
        simp [A, hzero]
      · right
        simp [A, hzero]
    · intro i
      -- Row sums descend from the real feasibility witness by cast injectivity.
      have hrowCast : (((∑ j, A i j : ℕ) : ℝ)) = r := by
        calc
        (((∑ j, A i j : ℕ) : ℝ)) = ∑ j, (((A i j : ℕ) : ℝ)) := by
          simp [Nat.cast_sum]
        _ = ∑ j, x i j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hAentry i j
        _ = r := hrow i
      exact_mod_cast hrowCast
    · intro j
      -- Column sums descend in the same way.
      have hcolCast : (((∑ i, A i j : ℕ) : ℝ)) = k := by
        calc
        (((∑ i, A i j : ℕ) : ℝ)) = ∑ i, (((A i j : ℕ) : ℝ)) := by
          simp [Nat.cast_sum]
        _ = ∑ i, x i j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hAentry i j
        _ = k := hcol j
      exact_mod_cast hcolCast
    · intro i i' hii'
      -- The LP constrains strict row pairs, so we orient an arbitrary distinct pair by order.
      have hrowPairDot := strictRowPair_dotProduct_eq
        hxBinary hyBinary hpair hy_le_fst hy_le_snd hlower
      obtain hlt | hgt := lt_or_gt_of_ne hii'
      · let p : StrictRowPair v := ⟨(i, i'), hlt⟩
        have hdotCast : (((dotProduct (A i) (A i') : ℕ) : ℝ)) = lam := by
          calc
          (((dotProduct (A i) (A i') : ℕ) : ℝ)) = dotProduct (x i) (x i') := hDotCast i i'
          _ = lam := by
            simpa [p] using hrowPairDot p
        exact_mod_cast hdotCast
      · let p : StrictRowPair v := ⟨(i', i), hgt⟩
        have hdotCast : (((dotProduct (A i) (A i') : ℕ) : ℝ)) = lam := by
          calc
          (((dotProduct (A i) (A i') : ℕ) : ℝ)) = dotProduct (x i) (x i') := hDotCast i i'
          _ = dotProduct (x i') (x i) := by
            simp [dotProduct_comm]
          _ = lam := by
            simpa [p] using hrowPairDot p
        exact_mod_cast hdotCast

end BlockDesign
