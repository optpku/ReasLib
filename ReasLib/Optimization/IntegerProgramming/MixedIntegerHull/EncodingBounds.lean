/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixedIntegerHull
public import ReasLib.Analysis.Convex.MatrixPolyhedron.EncodingBounds
import ReasLib.Algebra.Polynomial.NatEval
import ReasLib.LinearAlgebra.FinAppend
import ReasLib.Optimization.MixedInteger.Flattening
import ReasLib.Analysis.Convex.MatrixPolyhedron.Caratheodory
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Analysis.Convex.MatrixPolyhedron.Vertex
import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Encoding bounds for mixed-integer hulls

For a nonnegative rational mixed system, the bit lengths of hull vertices
and of rational facet-defining inequalities are uniformly bounded by
polynomials in the number of variables and the largest input entry's encoding
size. A feasible system also has a mixed-integer feasible point of polynomial
encoding size. Splitting each signed integer variable into its positive and
negative parts gives a corresponding feasibility bound for rational pure
integer systems without sign restrictions.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.8.2 and 4.8.3.
-/

public section

open scoped BigOperators Matrix

variable {m n p : ℕ}

/-- The flattened coefficient matrix for a nonnegative rational mixed system. -/
private def nonnegativeMixedFlatMatrix
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin (m + (n + p))) (Fin (n + p)) ℚ :=
  fun i ↦ Fin.addCases
    (fun k ↦ Fin.append (A k) (G k))
    (fun k j ↦ if j = k then -1 else 0)
    i

/-- The flattened right-hand side for a nonnegative rational mixed system. -/
private def nonnegativeMixedFlatRhs
    (b : Fin m → ℚ) : Fin (m + (n + p)) → ℚ :=
  Fin.addCases b (fun _ ↦ 0)

/-- The explicit flattened system presents exactly the original inequalities and coordinatewise
nonnegativity conditions. -/
private lemma memNonnegativeMixedFlatPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {u : Fin (n + p) → ℝ} :
    u ∈ rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G)
        (nonnegativeMixedFlatRhs b) ↔
      (Fin.appendEquiv n p).symm u ∈ nonnegative_rational_mixed_polyhedron A G b := by
  rw [mem_rational_matrix_polyhedron, nonnegative_rational_mixed_polyhedron_mem_iff]
  constructor
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi := hu (Fin.castAdd (n + p) i)
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, Fin.sum_univ_add, Fin.appendEquiv] using hi
    · intro j
      have hj := hu (Fin.natAdd m (Fin.castAdd p j))
      have hsum :
          ∑ k : Fin (n + p),
              (((if k = Fin.castAdd p j then (-1 : ℚ) else 0 : ℚ) : ℝ) * u k) =
            -u (Fin.castAdd p j) := by
        rw [Finset.sum_eq_single (Fin.castAdd p j)]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have hj' : -u (Fin.castAdd p j) ≤ 0 := by
        simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
          dotProduct, Fin.appendEquiv, hsum] using hj
      exact neg_nonpos.mp hj'
    · intro j
      have hj := hu (Fin.natAdd m (Fin.natAdd n j))
      have hsum :
          ∑ k : Fin (n + p),
              (((if k = Fin.natAdd n j then (-1 : ℚ) else 0 : ℚ) : ℝ) * u k) =
            -u (Fin.natAdd n j) := by
        rw [Finset.sum_eq_single (Fin.natAdd n j)]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have hj' : -u (Fin.natAdd n j) ≤ 0 := by
        simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
          dotProduct, Fin.appendEquiv, hsum] using hj
      exact neg_nonpos.mp hj'
  · rintro ⟨hmain, hx, hy⟩
    intro row
    refine Fin.addCases ?_ ?_ row
    · intro i
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, Fin.sum_univ_add, Fin.appendEquiv] using hmain i
    · intro k
      have hk : 0 ≤ u k := by
        refine Fin.addCases ?_ ?_ k
        · intro j
          simpa [Fin.appendEquiv] using hx j
        · intro j
          simpa [Fin.appendEquiv] using hy j
      have hsum :
          ∑ j : Fin (n + p),
              (((if j = k then (-1 : ℚ) else 0 : ℚ) : ℝ) * u j) = -u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      simpa [nonnegativeMixedFlatMatrix, nonnegativeMixedFlatRhs, Matrix.mulVec,
        dotProduct, hsum] using (neg_nonpos.mpr hk)

/-- The augmented flattened system has the same entry bound up to the fixed cost of `0` and `-1`. -/
private lemma nonnegativeMixedFlatMatrix_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {L : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
    (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L) :
    ∀ i j, EncodingSize.rational (nonnegativeMixedFlatMatrix A G i j) ≤ L + 3 := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro k
    refine Fin.addCases ?_ ?_ j
    · intro l
      simpa [nonnegativeMixedFlatMatrix] using
        (hA k l).trans (Nat.le_add_right L 3)
    · intro l
      simpa [nonnegativeMixedFlatMatrix] using
        (hG k l).trans (Nat.le_add_right L 3)
  · intro k
    by_cases hjk : j = k
    · simp [nonnegativeMixedFlatMatrix, hjk, EncodingSize.rational_eq]
    · simp [nonnegativeMixedFlatMatrix, hjk, EncodingSize.rational_eq]

/-- The augmented flattened right-hand side has the same entry bound up to a fixed constant. -/
private lemma nonnegativeMixedFlatRhs_encoding_le
    {b : Fin m → ℚ} {n p L : ℕ}
    (hb : ∀ i, EncodingSize.rational (b i) ≤ L) :
    ∀ i, EncodingSize.rational (nonnegativeMixedFlatRhs (n := n) (p := p) b i) ≤ L + 3 := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro k
    simpa [nonnegativeMixedFlatRhs] using
      (hb k).trans (Nat.le_add_right L 3)
  · intro k
    simp [nonnegativeMixedFlatRhs, EncodingSize.rational_eq]

/-- A nonempty polyhedron contained in the nonnegative orthant is pointed. -/
private lemma isPointed_of_nonempty_of_nonnegative
    {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ u ∈ P, 0 ≤ u) :
    is_pointed ℝ P := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rcases hP_nonempty with ⟨u, hu⟩
  funext i
  by_contra hri
  have hri' : r i ≠ 0 := by simpa using hri
  have htranslated :=
    (mem_linealitySpace_iff.mp hr) hu (-((u i + 1) / r i))
  have hnonnegative := hP_nonnegative _ htranslated i
  have hcoord :
      (u + (-((u i + 1) / r i)) • r) i = -1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hri']
    ring
  rw [hcoord] at hnonnegative
  norm_num at hnonnegative

/-- Every recession direction of a nonempty set in the nonnegative orthant is coordinatewise
nonnegative. -/
private lemma recessionDirection_nonnegative_of_nonnegative
    {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP_nonempty : P.Nonempty)
    (hP_nonnegative : ∀ u ∈ P, 0 ≤ u)
    {r : Fin d → ℝ} (hr : r ∈ recessionCone ℝ P) :
    0 ≤ r := by
  -- A negative coordinate would become negative after translating a feasible point far enough.
  rcases hP_nonempty with ⟨u, hu⟩
  intro i
  by_contra hri
  have hri_neg : r i < 0 := lt_of_not_ge hri
  let a : ℝ := (u i + 1) / (-r i)
  have ha : 0 ≤ a := by
    dsimp [a]
    have hui : 0 ≤ u i := hP_nonnegative u hu i
    have hnum : 0 ≤ u i + 1 := by linarith
    exact div_nonneg hnum (neg_nonneg.mpr hri_neg.le)
  have htranslated := (mem_recessionCone_iff.mp hr) hu a ha
  have hcoordinate := hP_nonnegative _ htranslated i
  have hri_ne : r i ≠ 0 := ne_of_lt hri_neg
  have hcoord : (u + a • r) i = -1 := by
    dsimp [a]
    change u i + ((u i + 1) / (-r i)) * r i = -1
    field_simp [hri_ne]
    ring
  rw [hcoord] at hcoordinate
  norm_num at hcoordinate

/-- Subtracting part of one coefficient in a nonnegative recession decomposition preserves
feasibility. -/
private lemma sub_scaledRay_mem_of_decomposition
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {u v : E} {q : ℕ}
    (r : Fin q → E) (c : Fin q → ℝ)
    (hv : v ∈ P)
    (hr : ∀ j, r j ∈ recessionCone ℝ P)
    (hc : ∀ j, 0 ≤ c j)
    (hu : u = v + ∑ j, c j • r j)
    (j : Fin q) {t : ℝ} (htc : t ≤ c j) :
    u - t • r j ∈ P := by
  -- Separate the selected summand and keep the remainder inside the recession cone.
  have htail :
      ∑ k ∈ (Finset.univ.erase j), c k • r k ∈ recessionCone ℝ P := by
    change ∑ k ∈ (Finset.univ.erase j), c k • r k ∈ recessionPointedCone ℝ P
    exact Submodule.sum_mem _ fun k _ ↦ smul_mem_recessionCone (hr k) (hc k)
  have hhead : (c j - t) • r j ∈ recessionCone ℝ P :=
    smul_mem_recessionCone (hr j) (sub_nonneg.mpr htc)
  have hdirection :
      (c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k ∈
        recessionCone ℝ P := by
    change (c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k ∈
      recessionPointedCone ℝ P
    exact add_mem hhead htail
  have htranslated := (mem_recessionCone_iff.mp hdirection) hv 1 zero_le_one
  have hsum :
      ∑ k, c k • r k = c j • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k := by
    rw [add_comm]
    exact (Finset.sum_erase_add Finset.univ (fun k ↦ c k • r k) (Finset.mem_univ j)).symm
  have heq : u - t • r j =
      v + ((c j - t) • r j + ∑ k ∈ (Finset.univ.erase j), c k • r k) := by
    rw [hu, hsum]
    module
  rw [heq]
  simpa only [one_smul] using htranslated

/-- The real absolute value of a rational is strictly smaller than two to its encoding size. -/
private lemma abs_ratCast_lt_twoPow_encoding (q : ℚ) :
    |(q : ℝ)| < (2 : ℝ) ^ EncodingSize.rational q := by
  -- The positive denominator can only decrease the numerator's absolute value.
  have hden : (1 : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast q.den_pos
  have hnum :
      ((q.num.natAbs : ℕ) : ℝ) < (2 : ℝ) ^ Nat.size q.num.natAbs := by
    exact_mod_cast Nat.lt_size_self q.num.natAbs
  have hquotient :
      ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) ≤
        (q.num.natAbs : ℕ) := by
    exact div_le_self (Nat.cast_nonneg q.num.natAbs) hden
  have hpow :
      (2 : ℝ) ^ Nat.size q.num.natAbs ≤
        (2 : ℝ) ^ EncodingSize.rational q := by
    apply pow_le_pow_right₀ (by norm_num)
    simp only [EncodingSize.rational_eq]
    omega
  rw [Rat.cast_def, abs_div]
  have hnumAbs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_abs]
    simp
  rw [hnumAbs, abs_of_nonneg (Nat.cast_nonneg q.den)]
  exact lt_of_le_of_lt hquotient (lt_of_lt_of_le hnum hpow)

/-- A coarse binary-size bound for a nonnegative integer dominated by one vertex term and finitely
many ray terms. -/
private lemma integerEncoding_le_of_lt_twoPow_add_mul
    (z V q R : ℕ)
    (hz : z < 2 ^ V + q * 2 ^ R) :
    Nat.size z + 1 ≤ V + q + R + 4 := by
  -- Dominate both summands by a common power of two and apply the characterization of `Nat.size`.
  have hq : q < 2 ^ (q + 1) := by
    exact lt_of_lt_of_le q.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q 1))
  have hleft : 2 ^ V ≤ 2 ^ (V + q + R + 2) := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hright : q * 2 ^ R < 2 ^ (V + q + R + 2) := by
    calc
      q * 2 ^ R < 2 ^ (q + 1) * 2 ^ R := Nat.mul_lt_mul_of_pos_right hq (by positivity)
      _ = 2 ^ (q + 1 + R) := by rw [← pow_add]
      _ ≤ 2 ^ (V + q + R + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
  have hzpow : z < 2 ^ (V + q + R + 3) := by
    calc
      z < 2 ^ V + q * 2 ^ R := hz
      _ < 2 ^ (V + q + R + 2) + 2 ^ (V + q + R + 2) :=
        Nat.add_lt_add_of_le_of_lt hleft hright
      _ = 2 ^ (V + q + R + 3) := by rw [← two_mul, ← pow_succ']
  have hsize : Nat.size z ≤ V + q + R + 3 := Nat.size_le.mpr hzpow
  omega

/-- Flattened mixed-integer membership is ambient flattened feasibility plus integrality of the first
coordinate block. -/
private lemma mem_image_nonnegativeMixedIntegerPoints_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {u : Fin (n + p) → ℝ} :
    u ∈ Fin.appendLinearEquiv n p '' rationalMixedIntegerLinearSet A G b ↔
      u ∈ rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G)
          (nonnegativeMixedFlatRhs b) ∧
        (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := by
  change u ∈ Fin.appendEquiv n p '' rationalMixedIntegerLinearSet A G b ↔ _
  rw [rationalMixedIntegerLinearSet_eq_mixed_integer_points,
    mem_flattened_mixed_integer_points_iff,
    memNonnegativeMixedFlatPolyhedron_iff]
  have hmem :
      u ∈ Fin.appendEquiv n p '' nonnegative_rational_mixed_polyhedron A G b ↔
        (Fin.appendEquiv n p).symm u ∈ nonnegative_rational_mixed_polyhedron A G b := by
    constructor
    · rintro ⟨xy, hxy, rfl⟩
      simpa using hxy
    · intro hu
      exact ⟨(Fin.appendEquiv n p).symm u, hu, (Fin.appendEquiv n p).apply_symm_apply u⟩
  rw [hmem]

/-- The selector row on the first flattened block evaluates to its selected coordinate. -/
private lemma sumFirstBlockSelectorRow_eq_active
    (u : Fin (n + p) → ℝ) (i : Fin n) (c : ℚ) :
    ∑ j : Fin (n + p),
        (((Fin.append
            (fun l : Fin n ↦ if l = i then c else 0)
            (fun _ : Fin p ↦ 0) j : ℚ) : ℝ) * u j) =
      (c : ℝ) * u (Fin.castAdd p i) := by
  -- Split the two coordinate blocks and collapse the unique nonzero term in the first block.
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The flattened nonnegative system augmented by paired selector rows fixing the integral block. -/
private def fixedIntegerBlockFlatMatrix
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) :
    Matrix (Fin ((m + (n + p)) + (n + n))) (Fin (n + p)) ℚ :=
  Matrix.of (Fin.append (fun i j ↦ nonnegativeMixedFlatMatrix A G i j)
    (Fin.append
      (fun i' ↦ Fin.append (fun j ↦ if j = i' then 1 else 0) (fun _ ↦ 0))
      (fun i' ↦ Fin.append (fun j ↦ if j = i' then -1 else 0) (fun _ ↦ 0))))

/-- The right-hand side of the flattened system whose first block is fixed to `x`. -/
private def fixedIntegerBlockFlatRhs
    (b : Fin m → ℚ) (x : Fin n → ℤ) :
    Fin ((m + (n + p)) + (n + n)) → ℚ :=
  fun i ↦ Fin.addCases
    (nonnegativeMixedFlatRhs b)
    (Fin.addCases (fun i' ↦ x i') (fun i' ↦ -(x i')))
    i

/-- The lower selector row of the fixed-block matrix is the negative first-block selector. -/
private lemma fixedIntegerBlockFlatMatrix_lowerRow
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) (i : Fin n) :
    fixedIntegerBlockFlatMatrix A G
        (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) =
      Fin.append (fun j ↦ if j = i then -1 else 0) (fun _ ↦ 0) := by
  funext j
  simp only [fixedIntegerBlockFlatMatrix, Matrix.of_apply, Fin.append_right]

/-- The lower selector row evaluates to the negative selected coordinate. -/
private lemma fixedIntegerBlockFlatMatrix_lowerRow_mulVec
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ) (u : Fin (n + p) → ℝ) (i : Fin n) :
    (((fixedIntegerBlockFlatMatrix A G).map (Rat.castHom ℝ)) *ᵥ u)
        (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) =
      (-1 : ℝ) * u (Fin.castAdd p i) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ j,
        ((fixedIntegerBlockFlatMatrix A G
          (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) j : ℚ) : ℝ) * u j =
        ∑ j,
          ((Fin.append (fun l ↦ if l = i then -1 else 0) (fun _ ↦ 0) j : ℚ) : ℝ) *
            u j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [congrFun (fixedIntegerBlockFlatMatrix_lowerRow A G i) j]
    _ = (-1 : ℝ) * u (Fin.castAdd p i) := by
      simpa using sumFirstBlockSelectorRow_eq_active u i (-1)

/-- The two selector right-hand sides are the prescribed integer coordinate and its negative. -/
private lemma fixedIntegerBlockFlatRhs_selectorRows
    (b : Fin m → ℚ) (x : Fin n → ℤ) (i : Fin n) :
    fixedIntegerBlockFlatRhs (p := p) b x
        (Fin.natAdd (m + (n + p)) (Fin.castAdd n i)) = (x i : ℚ) ∧
      fixedIntegerBlockFlatRhs (p := p) b x
        (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) = -(x i : ℚ) := by
  constructor
  · rw [fixedIntegerBlockFlatRhs, Fin.addCases_right, Fin.addCases_left]
  · rw [fixedIntegerBlockFlatRhs, Fin.addCases_right, Fin.addCases_right]

/-- Membership in the fixed-block augmented system is ambient feasibility together with equality of
the first block to the prescribed integer vector. -/
private lemma mem_fixedIntegerBlockFlatPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {x : Fin n → ℤ} {u : Fin (n + p) → ℝ} :
    u ∈ rational_matrix_polyhedron (fixedIntegerBlockFlatMatrix A G)
        (fixedIntegerBlockFlatRhs b x) ↔
      u ∈ rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G)
          (nonnegativeMixedFlatRhs b) ∧
        ∀ i : Fin n, u (Fin.castAdd p i) = (x i : ℝ) := by
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro hu
    constructor
    · rw [mem_rational_matrix_polyhedron]
      intro row
      have hrow := hu (Fin.castAdd (n + n) row)
      simpa [fixedIntegerBlockFlatMatrix, fixedIntegerBlockFlatRhs, Matrix.mulVec,
        dotProduct] using hrow
    · intro i
      have hupper := hu (Fin.natAdd (m + (n + p)) (Fin.castAdd n i))
      have hlower := hu (Fin.natAdd (m + (n + p)) (Fin.natAdd n i))
      have hupper' : u (Fin.castAdd p i) ≤ (x i : ℝ) := by
        have hrow :
            (((fixedIntegerBlockFlatMatrix A G).map (Rat.castHom ℝ)) *ᵥ u)
                (Fin.natAdd (m + (n + p)) (Fin.castAdd n i)) =
              u (Fin.castAdd p i) := by
          simpa [fixedIntegerBlockFlatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
             -Fin.natAdd_eq_addNat]
            using sumFirstBlockSelectorRow_eq_active u i 1
        simpa only [hrow, (fixedIntegerBlockFlatRhs_selectorRows (p := p) b x i).1,
          Rat.cast_intCast] using hupper
      have hlower' : -(u (Fin.castAdd p i)) ≤ -(x i : ℝ) := by
        have hrow :
            (((fixedIntegerBlockFlatMatrix A G).map (Rat.castHom ℝ)) *ᵥ u)
                (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) =
              (-1 : ℝ) * u (Fin.castAdd p i) := by
          exact fixedIntegerBlockFlatMatrix_lowerRow_mulVec A G u i
        simpa only [hrow, (fixedIntegerBlockFlatRhs_selectorRows (p := p) b x i).2,
          neg_one_mul, Rat.cast_neg, Rat.cast_intCast] using hlower
      exact le_antisymm hupper' (neg_le_neg_iff.mp hlower')
  · rintro ⟨hu, hfixed⟩
    rw [mem_rational_matrix_polyhedron] at hu
    intro row
    refine Fin.addCases ?_ ?_ row
    · intro s
      have hs := hu s
      simpa [fixedIntegerBlockFlatMatrix, fixedIntegerBlockFlatRhs, Matrix.mulVec,
        dotProduct] using hs
    · intro row'
      refine Fin.addCases ?_ ?_ row'
      · intro i
        have hrow :
            (((fixedIntegerBlockFlatMatrix A G).map (Rat.castHom ℝ)) *ᵥ u)
                (Fin.natAdd (m + (n + p)) (Fin.castAdd n i)) =
              u (Fin.castAdd p i) := by
          simpa [fixedIntegerBlockFlatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
             -Fin.natAdd_eq_addNat]
            using sumFirstBlockSelectorRow_eq_active u i 1
        simp only [hrow, hfixed i,
          (fixedIntegerBlockFlatRhs_selectorRows (p := p) b x i).1, Rat.cast_intCast]
        exact le_rfl
      · intro i
        have hrow :
            (((fixedIntegerBlockFlatMatrix A G).map (Rat.castHom ℝ)) *ᵥ u)
                (Fin.natAdd (m + (n + p)) (Fin.natAdd n i)) =
              (-1 : ℝ) * u (Fin.castAdd p i) := by
          exact fixedIntegerBlockFlatMatrix_lowerRow_mulVec A G u i
        simp only [hrow, hfixed i,
          (fixedIntegerBlockFlatRhs_selectorRows (p := p) b x i).2, neg_one_mul,
          Rat.cast_neg, Rat.cast_intCast]
        exact le_rfl

/-- Casting an integer to a rational adds at most the one denominator bit to its encoding. -/
private lemma rationalIntCast_encoding_le (z : ℤ) :
    EncodingSize.rational (z : ℚ) ≤ EncodingSize.integer z + 1 := by
  -- Integer casts have denominator one and preserve the numerator's absolute value.
  simp [EncodingSize.rational_eq, EncodingSize.integer_eq]

/-- The fixed-block augmented system has a uniform entrywise encoding bound. -/
private lemma fixedIntegerBlockFlatSystem_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {x : Fin n → ℤ} {L B : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
    (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L)
    (hb : ∀ i, EncodingSize.rational (b i) ≤ L)
    (hx : EncodingSize.integerVector x ≤ B) :
    (∀ i j, EncodingSize.rational (fixedIntegerBlockFlatMatrix A G i j) ≤ L + B + 4) ∧
      ∀ i,
        EncodingSize.rational (fixedIntegerBlockFlatRhs (n := n) (p := p) b x i) ≤
          L + B + 4 := by
  -- Base-system rows use the existing `L + 3` estimate; selector rows contain only `0`, `1`,
  -- and `-1`.
  constructor
  · intro i j
    refine Fin.addCases ?_ ?_ i
    · intro row
      have hbase :
          EncodingSize.rational (nonnegativeMixedFlatMatrix A G row j) ≤ L + 3 :=
        nonnegativeMixedFlatMatrix_encoding_le hA hG row j
      have hbound :
          EncodingSize.rational (nonnegativeMixedFlatMatrix A G row j) ≤ L + B + 4 :=
        hbase.trans (by omega)
      simpa [fixedIntegerBlockFlatMatrix] using hbound
    · intro row
      refine Fin.addCases ?_ ?_ row
      · intro k
        refine Fin.addCases ?_ ?_ j
        · intro l
          by_cases h : l = k
          · simp [fixedIntegerBlockFlatMatrix, h, EncodingSize.rational_eq, -Fin.natAdd_eq_addNat]
          · simp [fixedIntegerBlockFlatMatrix, h, EncodingSize.rational_eq, -Fin.natAdd_eq_addNat]
        · intro l
          simp [fixedIntegerBlockFlatMatrix, EncodingSize.rational_eq, -Fin.natAdd_eq_addNat]
      · intro k
        refine Fin.addCases ?_ ?_ j
        · intro l
          by_cases h : l = k
          · subst l
            rw [fixedIntegerBlockFlatMatrix_lowerRow]
            simp [EncodingSize.rational_eq]
          · rw [fixedIntegerBlockFlatMatrix_lowerRow]
            simp [h, EncodingSize.rational_eq]
        · intro l
          rw [fixedIntegerBlockFlatMatrix_lowerRow]
          simp [EncodingSize.rational_eq]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro row
      have hbase :
          EncodingSize.rational
              (nonnegativeMixedFlatRhs (n := n) (p := p) b row) ≤ L + 3 :=
        nonnegativeMixedFlatRhs_encoding_le hb row
      have hbound :
          EncodingSize.rational
              (nonnegativeMixedFlatRhs (n := n) (p := p) b row) ≤ L + B + 4 :=
        hbase.trans (by omega)
      simpa [fixedIntegerBlockFlatRhs] using hbound
    · intro row
      refine Fin.addCases ?_ ?_ row
      · intro k
        have hk : EncodingSize.integer (x k) ≤ EncodingSize.integerVector x := by
          rw [EncodingSize.integerVector_eq_sum]
          exact Finset.single_le_sum
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
              Nat.zero_le (EncodingSize.integer (x i)))
            (Finset.mem_univ k)
        have hcast := rationalIntCast_encoding_le (x k)
        rw [(fixedIntegerBlockFlatRhs_selectorRows b x k).1]
        exact hcast.trans (by omega)
      · intro k
        have hk : EncodingSize.integer (x k) ≤ EncodingSize.integerVector x := by
          rw [EncodingSize.integerVector_eq_sum]
          exact Finset.single_le_sum
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
              Nat.zero_le (EncodingSize.integer (x i)))
            (Finset.mem_univ k)
        have hcast := rationalIntCast_encoding_le (-x k)
        have hneg : EncodingSize.integer (-x k) = EncodingSize.integer (x k) := by
          simp [EncodingSize.integer_eq]
        rw [hneg] at hcast
        rw [(fixedIntegerBlockFlatRhs_selectorRows b x k).2]
        simpa only [Rat.cast_intCast] using! hcast.trans (by omega)

/-- Fixing the integral block turns a mixed-hull vertex into a vertex of the augmented rational
polyhedron. -/
private lemma memExtremePoints_fixedIntegerBlockFlatPolyhedron
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ} {x : Fin n → ℤ} {xy : MixedRealPoint n p}
    (hxy : xy ∈
      (convexHull ℝ (rationalMixedIntegerLinearSet A G b)).extremePoints ℝ)
    (hx : xy.1 = fun i ↦ (x i : ℝ)) :
    Fin.appendLinearEquiv n p xy ∈
      (rational_matrix_polyhedron (fixedIntegerBlockFlatMatrix A G)
        (fixedIntegerBlockFlatRhs b x)).extremePoints ℝ := by
  let e := Fin.appendLinearEquiv n p
  let S := rationalMixedIntegerLinearSet A G b
  let Pfix := rational_matrix_polyhedron (fixedIntegerBlockFlatMatrix A G)
    (fixedIntegerBlockFlatRhs b x)
  have hflatExtreme : e xy ∈ (convexHull ℝ (e '' S)).extremePoints ℝ := by
    have himage : e xy ∈ (e '' convexHull ℝ S).extremePoints ℝ := by
      rw [← image_extremePoints e]
      exact ⟨xy, hxy, rfl⟩
    have hconv : e '' convexHull ℝ S = convexHull ℝ (e '' S) := by
      simpa using LinearMap.image_convexHull
        (e : MixedRealPoint n p →ₗ[ℝ] (Fin (n + p) → ℝ)) S
    rw [hconv] at himage
    exact himage
  have hfixSubset : Pfix ⊆ e '' S := by
    intro u hu
    have hspec := mem_fixedIntegerBlockFlatPolyhedron_iff.mp hu
    let uv : MixedRealPoint n p := e.symm u
    have huv_eq : (Fin.appendEquiv n p).symm u = uv := by
      apply (Fin.appendEquiv n p).injective
      rw [Equiv.apply_symm_apply]
      calc
        u = e uv := (e.apply_symm_apply u).symm
        _ = Fin.appendEquiv n p uv := Fin.appendLinearEquiv_apply uv
    have huvP : uv ∈ nonnegative_rational_mixed_polyhedron A G b := by
      rw [← huv_eq]
      exact memNonnegativeMixedFlatPolyhedron_iff.mp hspec.1
    have huvFirst : uv.1 = fun i ↦ (x i : ℝ) := by
      funext i
      have happly : e uv = u := e.apply_symm_apply u
      have hcoord := congrFun happly (Fin.castAdd p i)
      rw [Fin.appendLinearEquiv_apply] at hcoord
      simpa [Fin.appendEquiv] using hcoord.trans (hspec.2 i)
    have huvLattice : uv ∈ mixed_integer_lattice n p := by
      rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff]
      exact ⟨x, by simpa [Function.comp_def] using huvFirst⟩
    have huvS : uv ∈ S := by
      dsimp only [S]
      rw [rationalMixedIntegerLinearSet_eq_mixed_integer_points]
      exact mem_mixed_integer_points_iff.mpr ⟨huvP, huvLattice⟩
    exact ⟨uv, huvS, e.apply_symm_apply u⟩
  rw [mem_extremePoints_iff_left] at hflatExtreme ⊢
  refine ⟨?_, ?_⟩
  · rw [mem_fixedIntegerBlockFlatPolyhedron_iff]
    constructor
    · have hxyMem : xy ∈ S := extremePoints_convexHull_subset hxy
      dsimp only [S] at hxyMem
      rw [rationalMixedIntegerLinearSet_eq_mixed_integer_points] at hxyMem
      have hxyP := (mem_mixed_integer_points_iff.mp hxyMem).1
      rw [memNonnegativeMixedFlatPolyhedron_iff]
      have hflat := Fin.appendLinearEquiv_apply xy
      rw [hflat]
      simpa using hxyP
    · intro i
      rw [Fin.appendLinearEquiv_apply]
      simpa [Fin.appendEquiv] using congrFun hx i
  · intro u hu v hv hsegment
    exact hflatExtreme.2 u
      (subset_convexHull ℝ (e '' S) (hfixSubset hu)) v
      (subset_convexHull ℝ (e '' S) (hfixSubset hv)) hsegment

/-- The integral block of every mixed-hull vertex has uniformly polynomially bounded encoding size. -/
private lemma existsPolynomialIntegralBlockEncodingBound :
    ∃ πx : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i, EncodingSize.rational (b i) ≤ L)
        (xy : MixedRealPoint n p)
        (hxy : xy ∈
          (convexHull ℝ (rationalMixedIntegerLinearSet A G b)).extremePoints ℝ)
        (x : Fin n → ℤ)
        (hx : xy.1 = fun i ↦ (x i : ℝ)),
        EncodingSize.integerVector x ≤ πx.eval (n + p + L) := by
  classical
  obtain ⟨πv, hπv⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  obtain ⟨πr, hπr⟩ :=
    rational_extreme_rays_have_polynomially_bounded_rescaled_encoding_size
  let shift : Polynomial ℕ := Polynomial.X + Polynomial.C 3
  let vertexBound : Polynomial ℕ := πv.comp shift
  let rayBound : Polynomial ℕ := πr.comp shift
  let πx : Polynomial ℕ :=
    Polynomial.X *
      (vertexBound + Polynomial.X * rayBound + Polynomial.X + Polynomial.C 4)
  refine ⟨πx, ?_⟩
  intro m n p A G b L hA hG hb xy hxy x hx
  let P : Set (Fin (n + p) → ℝ) :=
    rational_matrix_polyhedron (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b)
  let u : Fin (n + p) → ℝ := Fin.appendLinearEquiv n p xy
  let T : ℕ := n + p + L
  let V : ℕ := πv.eval (T + 3)
  let R : ℕ := πr.eval (T + 3)
  have hflatA :
      ∀ i j, EncodingSize.rational (nonnegativeMixedFlatMatrix A G i j) ≤ L + 3 :=
    nonnegativeMixedFlatMatrix_encoding_le hA hG
  have hflatb :
      ∀ i, EncodingSize.rational (nonnegativeMixedFlatRhs b i) ≤ L + 3 :=
    nonnegativeMixedFlatRhs_encoding_le (n := n) (p := p) hb
  have hxyMem : xy ∈ rationalMixedIntegerLinearSet A G b :=
    extremePoints_convexHull_subset hxy
  have huImage :
      u ∈ Fin.appendLinearEquiv n p '' rationalMixedIntegerLinearSet A G b :=
    ⟨xy, hxyMem, rfl⟩
  have huSpec := mem_image_nonnegativeMixedIntegerPoints_iff.mp huImage
  have huP : u ∈ P := huSpec.1
  have huInt : (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := huSpec.2
  have hP_nonempty : P.Nonempty := ⟨u, huP⟩
  have hP_nonnegative : ∀ w ∈ P, 0 ≤ w := by
    intro w hw
    have hw' := memNonnegativeMixedFlatPolyhedron_iff.mp hw
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa [Fin.appendEquiv] using hw'.2.1 i
    · intro j
      simpa [Fin.appendEquiv] using hw'.2.2 j
  have hP_polyhedron : is_polyhedron P := by
    exact ⟨m + (n + p), (nonnegativeMixedFlatMatrix A G).map (Rat.castHom ℝ),
      fun i ↦ (nonnegativeMixedFlatRhs b i : ℝ), rfl⟩
  have hP_pointed : is_pointed ℝ P :=
    isPointed_of_nonempty_of_nonnegative hP_nonempty hP_nonnegative
  have huExtreme :
      u ∈
        (convexHull ℝ
          (Fin.appendLinearEquiv n p ''
            rationalMixedIntegerLinearSet A G b)).extremePoints ℝ := by
    have himage : u ∈ (Fin.appendLinearEquiv n p ''
        convexHull ℝ (rationalMixedIntegerLinearSet A G b)).extremePoints ℝ := by
      rw [← image_extremePoints (Fin.appendLinearEquiv n p)]
      exact ⟨xy, hxy, rfl⟩
    have hconv :
        Fin.appendLinearEquiv n p ''
            convexHull ℝ (rationalMixedIntegerLinearSet A G b) =
          convexHull ℝ
            (Fin.appendLinearEquiv n p '' rationalMixedIntegerLinearSet A G b) := by
      simpa using LinearMap.image_convexHull
        (Fin.appendLinearEquiv n p :
          MixedRealPoint n p →ₗ[ℝ] (Fin (n + p) → ℝ))
        (rationalMixedIntegerLinearSet A G b)
    rw [hconv] at himage
    exact himage
  rcases exists_vertex_convex_combination_add_extreme_ray_conic_combination
      hP_polyhedron hP_pointed huP with
    ⟨vertexPart, vertices, hvertices, _hverticesIndependent, hvertexPart,
      _hverticesCard, q, rays, hrays, _hraysIndependent, hqSpan,
      coeff, hcoeff, huDecomp⟩
  have hq : q ≤ n + p := by
    calc
      q ≤ Module.finrank ℝ (Submodule.span ℝ (recessionCone ℝ P)) := hqSpan
      _ ≤ Module.finrank ℝ (Fin (n + p) → ℝ) := Submodule.finrank_le _
      _ = n + p := by simp
  choose vertexQ hvertexQ hvertexQSize using
    fun w : ↑vertices ↦
      hπv (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b) (L + 3)
        hflatA hflatb w (hvertices w.property)
  choose scale hscalePos rayQ hrayQ hrayQSize using
    fun j : Fin q ↦
      hπr (nonnegativeMixedFlatMatrix A G) (nonnegativeMixedFlatRhs b) (L + 3)
        hflatA hflatb (rays j) (hrays j)
  let rayInt : Fin q → Fin (n + p) → ℤ :=
    fun j ↦ common_denominator_scaled_vector (rayQ j)
  let rayScale : Fin q → ℝ :=
    fun j ↦ (rational_vector_common_denominator (rayQ j) : ℝ) * scale j
  have hrayScalePos : ∀ j, 0 < rayScale j := by
    intro j
    have hden := Nat.pos_of_ne_zero (rational_vector_common_denominator_ne_zero (rayQ j))
    exact mul_pos (by exact_mod_cast hden) (hscalePos j)
  have hrayInt_eq :
      ∀ j, (fun k ↦ (rayInt j k : ℝ)) = rayScale j • rays j := by
    intro j
    calc
      (fun k ↦ (rayInt j k : ℝ)) =
          (rational_vector_common_denominator (rayQ j) : ℝ) •
            (fun k ↦ (rayQ j k : ℝ)) := by
              simpa [rayInt] using common_denominator_scaled_vector_eq_smul_real (rayQ j)
      _ = (rational_vector_common_denominator (rayQ j) : ℝ) •
            (scale j • rays j) := by rw [hrayQ j]
      _ = rayScale j • rays j := by rw [smul_smul]
  have hrayIntSize :
      ∀ j, EncodingSize.integerVector (rayInt j) ≤ (n + p) * R := by
    intro j
    calc
      EncodingSize.integerVector (rayInt j) ≤
          (n + p) * EncodingSize.rationalVector (rayQ j) := by
            simpa [rayInt] using common_denominator_scaled_vector_encoding_size_le (rayQ j)
      _ ≤ (n + p) * R := by
        apply Nat.mul_le_mul_left
        simpa [R, T, Nat.add_assoc] using hrayQSize j
  have hrayNonnegative : ∀ j, 0 ≤ rays j := by
    intro j
    exact recessionDirection_nonnegative_of_nonnegative hP_nonempty hP_nonnegative
      (isExtremeRayOfPolyhedron_mem_recessionCone (hrays j))
  have hrayIntNonnegative : ∀ j k, 0 ≤ rayInt j k := by
    intro j k
    have hreal : (0 : ℝ) ≤ (rayInt j k : ℝ) := by
      have hcoord := congrFun (hrayInt_eq j) k
      simp only [Pi.smul_apply, smul_eq_mul] at hcoord
      rw [hcoord]
      exact mul_nonneg (hrayScalePos j).le (hrayNonnegative j k)
    exact_mod_cast hreal
  have hcoeff_lt : ∀ j, coeff j < rayScale j := by
    intro j
    by_contra hnot
    have hscale_le : rayScale j ≤ coeff j := le_of_not_gt hnot
    have hminusP : u - (fun k ↦ (rayInt j k : ℝ)) ∈ P := by
      have hminus := sub_scaledRay_mem_of_decomposition rays coeff
        (P := P) (u := u) (v := vertexPart)
        (convexHull_min (fun w hw ↦ extremePoints_subset (hvertices hw))
          hP_polyhedron.convex hvertexPart)
        (fun k ↦ isExtremeRayOfPolyhedron_mem_recessionCone (hrays k)) hcoeff huDecomp j
        hscale_le
      rw [← hrayInt_eq j] at hminus
      exact hminus
    have hplusP : u + (fun k ↦ (rayInt j k : ℝ)) ∈ P := by
      have hzRec : (fun k ↦ (rayInt j k : ℝ)) ∈ recessionCone ℝ P := by
        rw [hrayInt_eq j]
        exact smul_mem_recessionCone
          (isExtremeRayOfPolyhedron_mem_recessionCone (hrays j)) (hrayScalePos j).le
      simpa using (mem_recessionCone_iff.mp hzRec) huP 1 zero_le_one
    have huFirst : ∀ i : Fin n, u (Fin.castAdd p i) = (x i : ℝ) := by
      intro i
      dsimp [u]
      rw [Fin.appendLinearEquiv_apply]
      simpa [Fin.appendEquiv] using congrFun hx i
    have hminusInt :
        (fun i : Fin n ↦
          (u - fun k ↦ (rayInt j k : ℝ)) (Fin.castAdd p i)) ∈ integerVectors n := by
      rw [mem_integerVectors_iff]
      refine ⟨fun i ↦ x i - rayInt j (Fin.castAdd p i), ?_⟩
      funext i
      simp [huFirst i]
    have hplusInt :
        (fun i : Fin n ↦
          (u + fun k ↦ (rayInt j k : ℝ)) (Fin.castAdd p i)) ∈ integerVectors n := by
      rw [mem_integerVectors_iff]
      refine ⟨fun i ↦ x i + rayInt j (Fin.castAdd p i), ?_⟩
      funext i
      simp [huFirst i]
    have hminusImage :
        u - (fun k ↦ (rayInt j k : ℝ)) ∈
          Fin.appendLinearEquiv n p '' rationalMixedIntegerLinearSet A G b :=
      mem_image_nonnegativeMixedIntegerPoints_iff.mpr ⟨hminusP, hminusInt⟩
    have hplusImage :
        u + (fun k ↦ (rayInt j k : ℝ)) ∈
          Fin.appendLinearEquiv n p '' rationalMixedIntegerLinearSet A G b :=
      mem_image_nonnegativeMixedIntegerPoints_iff.mpr ⟨hplusP, hplusInt⟩
    have hminusEq :
        u - (fun k ↦ (rayInt j k : ℝ)) = u :=
      (mem_extremePoints_iff_left.mp huExtreme).2 _
        (subset_convexHull ℝ _ hminusImage) _
        (subset_convexHull ℝ _ hplusImage)
        (mem_openSegment_sub_add u (fun k ↦ (rayInt j k : ℝ)))
    have hrayIntZero : (fun k ↦ (rayInt j k : ℝ)) = 0 := sub_eq_self.mp hminusEq
    have hscaledZero : rayScale j • rays j = 0 := by
      rw [← hrayInt_eq j]
      exact hrayIntZero
    have hrayZero : rays j = 0 := (smul_eq_zero.mp hscaledZero).resolve_left
      (ne_of_gt (hrayScalePos j))
    exact (extremeRay_ne_zero (isExtremeRayOfPolyhedron_iff.mp (hrays j))) hrayZero
  have hvertexCoordinate :
      ∀ k : Fin (n + p), vertexPart k < (2 : ℝ) ^ V := by
    intro k
    have hhalfspace : Convex ℝ {w : Fin (n + p) → ℝ | w k < (2 : ℝ) ^ V} := by
      simpa using convex_halfSpace_lt
        (LinearMap.proj k : (Fin (n + p) → ℝ) →ₗ[ℝ] ℝ).isLinear
        ((2 : ℝ) ^ V)
    refine convexHull_min ?_ hhalfspace hvertexPart
    intro w hw
    let ws : ↑vertices := ⟨w, hw⟩
    have hcoordSize : EncodingSize.rational (vertexQ ws k) ≤ V := by
      have hone :
          EncodingSize.rational (vertexQ ws k) ≤
            EncodingSize.rationalVector (vertexQ ws) := by
        rw [EncodingSize.rationalVector_eq_sum]
        exact Finset.single_le_sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + p)))) ↦
            Nat.zero_le (EncodingSize.rational (vertexQ ws i)))
          (Finset.mem_univ k)
      exact hone.trans (by simpa [V, T, Nat.add_assoc] using hvertexQSize ws)
    have hpow :
        (2 : ℝ) ^ EncodingSize.rational (vertexQ ws k) ≤ (2 : ℝ) ^ V :=
      pow_le_pow_right₀ (by norm_num) hcoordSize
    calc
      w k = (vertexQ ws k : ℝ) := congrFun (hvertexQ ws) k
      _ ≤ |(vertexQ ws k : ℝ)| := le_abs_self _
      _ < (2 : ℝ) ^ EncodingSize.rational (vertexQ ws k) :=
        abs_ratCast_lt_twoPow_encoding _
      _ ≤ (2 : ℝ) ^ V := hpow
  have hcoordinateEncoding :
      ∀ i : Fin n,
        EncodingSize.integer (x i) ≤ V + (n + p) * R + (n + p) + 4 := by
    intro i
    let k : Fin (n + p) := Fin.castAdd p i
    have huFirst : u k = (x i : ℝ) := by
      dsimp [u]
      rw [Fin.appendLinearEquiv_apply]
      simpa [k, Fin.appendEquiv] using congrFun hx i
    have hterm : ∀ j, coeff j * rays j k ≤ (rayInt j k : ℝ) := by
      intro j
      have hz := congrFun (hrayInt_eq j) k
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [hz]
      exact mul_le_mul_of_nonneg_right (hcoeff_lt j).le (hrayNonnegative j k)
    have hsum :
        ∑ j, coeff j * rays j k ≤ ∑ j, (rayInt j k : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have hrayCoordinate : ∀ j, (rayInt j k).natAbs < 2 ^ ((n + p) * R) := by
      intro j
      have hentry : EncodingSize.integer (rayInt j k) ≤
          EncodingSize.integerVector (rayInt j) := by
        rw [EncodingSize.integerVector_eq_sum]
        exact Finset.single_le_sum
          (fun l (_ : l ∈ (Finset.univ : Finset (Fin (n + p)))) ↦
            Nat.zero_le (EncodingSize.integer (rayInt j l)))
          (Finset.mem_univ k)
      have hsize : Nat.size (rayInt j k).natAbs ≤ (n + p) * R := by
        have := hentry.trans (hrayIntSize j)
        simp only [EncodingSize.integer_eq] at this
        omega
      exact Nat.lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) hsize)
    have hrayCast : ∀ j, (rayInt j k : ℝ) < (2 : ℝ) ^ ((n + p) * R) := by
      intro j
      have hnonneg := hrayIntNonnegative j k
      have hcoord := hrayCoordinate j
      have hnatCast :
          ((rayInt j k).natAbs : ℝ) < (2 : ℝ) ^ ((n + p) * R) := by
        exact_mod_cast hcoord
      calc
        (rayInt j k : ℝ) = |(rayInt j k : ℝ)| :=
          (abs_of_nonneg (Int.cast_nonneg hnonneg)).symm
        _ = ((rayInt j k).natAbs : ℝ) := by
          rw [← Int.cast_abs]
          exact (Nat.cast_natAbs (rayInt j k)).symm
        _ < (2 : ℝ) ^ ((n + p) * R) := hnatCast
    have hsumBound :
        ∑ j, (rayInt j k : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by
      calc
        ∑ j, (rayInt j k : ℝ) ≤ ∑ _j : Fin q, (2 : ℝ) ^ ((n + p) * R) :=
          Finset.sum_le_sum fun j _ ↦ (hrayCast j).le
        _ = (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by simp
    have hrealBound :
        (x i : ℝ) < (2 : ℝ) ^ V + (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) := by
      calc
        (x i : ℝ) = vertexPart k + ∑ j, coeff j * rays j k := by
          rw [← huFirst]
          have hcoord := congrFun huDecomp k
          simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
        _ ≤ vertexPart k + ∑ j, (rayInt j k : ℝ) := add_le_add_right hsum _
        _ < (2 : ℝ) ^ V + ∑ j, (rayInt j k : ℝ) :=
          add_lt_add_left (hvertexCoordinate k) _
        _ ≤ (2 : ℝ) ^ V + (q : ℝ) * (2 : ℝ) ^ ((n + p) * R) :=
          add_le_add_right hsumBound _
    have hxiNonnegative : 0 ≤ x i := by
      have huNonnegative : (0 : ℝ) ≤ u k := hP_nonnegative u huP k
      rw [huFirst] at huNonnegative
      simpa only [Int.cast_nonneg_iff] using huNonnegative
    have hnatBound :
        (x i).natAbs < 2 ^ V + q * 2 ^ ((n + p) * R) := by
      have hcastNatAbs : ((x i).natAbs : ℝ) = (x i : ℝ) := by
        calc
          ((x i).natAbs : ℝ) = ((|x i| : ℤ) : ℝ) := Nat.cast_natAbs (x i)
          _ = |(x i : ℝ)| := Int.cast_abs
          _ = (x i : ℝ) := abs_of_nonneg (Int.cast_nonneg hxiNonnegative)
      have hrealNatAbs :
          ((x i).natAbs : ℝ) <
            (((2 ^ V + q * 2 ^ ((n + p) * R) : ℕ) : ℝ)) := by
        rw [hcastNatAbs]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hrealBound
      exact_mod_cast hrealNatAbs
    have henc := integerEncoding_le_of_lt_twoPow_add_mul
      (x i).natAbs V q ((n + p) * R) hnatBound
    simp only [EncodingSize.integer_eq]
    exact henc.trans (by omega)
  have hintegerVector :
      EncodingSize.integerVector x ≤
        n * (V + (n + p) * R + (n + p) + 4) := by
    rw [EncodingSize.integerVector_eq_sum]
    calc
      ∑ i : Fin n, EncodingSize.integer (x i) ≤
          ∑ _i : Fin n, (V + (n + p) * R + (n + p) + 4) :=
        Finset.sum_le_sum fun i _ ↦ hcoordinateEncoding i
      _ = n * (V + (n + p) * R + (n + p) + 4) := by simp
  have hn : n ≤ T := by omega
  have hd : n + p ≤ T := by omega
  have hinside :
      V + (n + p) * R + (n + p) + 4 ≤ V + T * R + T + 4 := by
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right R hd) V) hd) 4
  calc
    EncodingSize.integerVector x ≤
        n * (V + (n + p) * R + (n + p) + 4) := hintegerVector
    _ ≤ T * (V + T * R + T + 4) := Nat.mul_le_mul hn hinside
    _ = πx.eval T := by
      simp [πx, vertexBound, rayBound, shift, V, R, Polynomial.eval_comp, T,
        Nat.add_assoc, Nat.mul_add, Nat.add_mul]

/-- There is a uniform polynomial bound such that, for every rational mixed system
`A x + G y ≤ b` with nonnegativity constraints and entrywise encoding bound `L`, every vertex of
the convex hull of the mixed-integer feasible region admits an integral `x`-block and a rational `y`-block whose
total encoding size is bounded by that polynomial evaluated at `n + p + L`. -/
theorem mixed_integer_hull_vertex_encoding_bound :
    ∃ π : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i : Fin m, ∀ j : Fin p, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
        (xy : MixedRealPoint n p)
        (hxy :
          xy ∈
            (convexHull ℝ
              (rationalMixedIntegerLinearSet A G b)).extremePoints ℝ),
        ∃ x : Fin n → ℤ,
          ∃ y : Fin p → ℚ,
            xy = ((fun i ↦ (x i : ℝ)), fun j ↦ (y j : ℝ)) ∧
              EncodingSize.integerVector x + EncodingSize.rationalVector y ≤
                π.eval (n + p + L) := by
    classical
    obtain ⟨πx, hπx⟩ := existsPolynomialIntegralBlockEncodingBound
    obtain ⟨πv, hπv⟩ := rational_vertices_have_polynomially_bounded_encoding_size
    let π : Polynomial ℕ :=
      πx + πv.comp (Polynomial.X + πx + Polynomial.C 4)
    refine ⟨π, ?_⟩
    intro m n p A G b L hA hG hb xy hxy
    -- Combine the integral-block certificate with the fixed-fiber vertex certificate.
    -- First control the integral block by the pointed vertex-and-ray decomposition.
    have hxyMixed : xy ∈ (convexHull ℝ
        (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))).extremePoints ℝ := by
      rwa [← rationalMixedIntegerLinearSet_eq_mixed_integer_points]
    rcases MixedRealPoint.exists_int_fst_of_extremePoints_mixedIntegerHull hxyMixed with ⟨x, hx⟩
    have hxSize : EncodingSize.integerVector x ≤ πx.eval (n + p + L) :=
      hπx A G b L hA hG hb xy hxy x hx
    have hfixedBounds :=
      fixedIntegerBlockFlatSystem_encoding_le hA hG hb hxSize
    have hfixedExtreme :=
      memExtremePoints_fixedIntegerBlockFlatPolyhedron hxy hx
    -- Apply the rational polyhedron vertex bound to the fixed-block fiber.
    rcases hπv
        (fixedIntegerBlockFlatMatrix A G) (fixedIntegerBlockFlatRhs b x)
        (L + πx.eval (n + p + L) + 4) hfixedBounds.1 hfixedBounds.2
        (Fin.appendLinearEquiv n p xy) hfixedExtreme with
      ⟨v, hv, hvSize⟩
    let y : Fin p → ℚ := fun j ↦ v (Fin.natAdd n j)
    have hxyRepresentation :
        xy = ((fun i ↦ (x i : ℝ)), fun j ↦ (y j : ℝ)) := by
      apply Prod.ext
      · exact hx
      · funext j
        have hj := congrFun hv (Fin.natAdd n j)
        rw [Fin.appendLinearEquiv_apply] at hj
        simpa [y, Fin.appendEquiv] using hj
    have hySize : EncodingSize.rationalVector y ≤ EncodingSize.rationalVector v := by
      rw [EncodingSize.rationalVector_eq_sum, EncodingSize.rationalVector_eq_sum,
        Fin.sum_univ_add]
      exact Nat.le_add_left _ _
    refine ⟨x, y, hxyRepresentation, ?_⟩
    calc
      EncodingSize.integerVector x + EncodingSize.rationalVector y ≤
          πx.eval (n + p + L) + EncodingSize.rationalVector v :=
        Nat.add_le_add hxSize hySize
      _ ≤ πx.eval (n + p + L) +
          πv.eval ((n + p) + (L + πx.eval (n + p + L) + 4)) :=
        Nat.add_le_add_left hvSize _
      _ = π.eval (n + p + L) := by
        simp [π, Polynomial.eval_comp, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The convex hull of the nonnegative mixed-integer points remains coordinatewise
nonnegative in both blocks. -/
private lemma nonnegativeMixedIntegerHull_nonnegative
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    {xy : MixedRealPoint n p}
    (hxy : xy ∈ convexHull ℝ
      (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))) :
    0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  -- First place every generating mixed-integer point in the product nonnegative orthant.
  have horthant :
      xy ∈ {uv : MixedRealPoint n p | 0 ≤ uv.1 ∧ 0 ≤ uv.2} := by
    refine convexHull_min ?_ ?_ hxy
    · intro uv huv
      have huvSpec := mem_nonnegative_rational_mixed_integer_points_iff.mp huv
      exact ⟨huvSpec.2.1, huvSpec.2.2.1⟩
    · intro u hu v hv a c ha hc hac
      -- Coordinatewise nonnegativity is preserved by convex combinations.
      constructor
      · intro i
        exact add_nonneg (smul_nonneg ha (hu.1 i)) (smul_nonneg hc (hv.1 i))
      · intro j
        exact add_nonneg (smul_nonneg ha (hu.2 j)) (smul_nonneg hc (hv.2 j))
  exact horthant

/-- If a nonnegative rational mixed-integer system is feasible, the convex hull of its
mixed-integer feasible points has an extreme point. -/
private lemma nonnegativeMixedIntegerHull_extremePoints_nonempty
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ)
    (hfeasible : Set.Nonempty
      (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))) :
    Set.Nonempty
      ((convexHull ℝ
        (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))).extremePoints ℝ) := by
  let H := convexHull ℝ (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))
  let e := Fin.appendLinearEquiv n p
  have hflatRational : is_rational_polyhedron (e '' H) := by
    exact nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron A G b
  have hflatPolyhedron : is_polyhedron (e '' H) := by
    rcases hflatRational with ⟨q, M, c, hpresentation⟩
    exact ⟨q, M.map (Rat.castHom ℝ), fun i ↦ (c i : ℝ), hpresentation⟩
  have hflatNonempty : Set.Nonempty (e '' H) := by
    rcases hfeasible with ⟨xy, hxy⟩
    exact ⟨e xy, xy, subset_convexHull ℝ _ hxy, rfl⟩
  have hflatNonnegative : ∀ u ∈ e '' H, 0 ≤ u := by
    rintro u ⟨xy, hxy, rfl⟩
    have hxyNonnegative := nonnegativeMixedIntegerHull_nonnegative hxy
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa [e, Fin.appendLinearEquiv_apply, Fin.appendEquiv] using
        hxyNonnegative.1 i
    · intro j
      simpa [e, Fin.appendLinearEquiv_apply, Fin.appendEquiv] using
        hxyNonnegative.2 j
  have hflatPointed : is_pointed ℝ (e '' H) :=
    isPointed_of_nonempty_of_nonnegative hflatNonempty hflatNonnegative
  -- A nonempty pointed polyhedron has a vertex; linear equivalence transports it back to `H`.
  obtain ⟨u, hu⟩ :=
    (polyhedron_extremePoints_nonempty_iff_is_pointed
      hflatPolyhedron hflatNonempty).2 hflatPointed
  rw [← image_extremePoints e H] at hu
  rcases hu with ⟨xy, hxy, _⟩
  exact ⟨xy, hxy⟩

/-- For every feasible nonnegative rational mixed-integer system whose coefficients have
encoding size at most `L`, there is a feasible point with an integral `x`-block and a rational
`y`-block whose combined encoding size is bounded by a uniform polynomial in `n + p + L`. -/
theorem mixed_integer_feasibility_certificate_bound :
    ∃ π : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i : Fin m, ∀ j : Fin p, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
        (hfeasible : Set.Nonempty
          (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))),
        ∃ x : Fin n → ℤ,
          ∃ y : Fin p → ℚ,
            ((fun i ↦ (x i : ℝ)), fun j ↦ (y j : ℝ)) ∈
                mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b) ∧
              EncodingSize.integerVector x + EncodingSize.rationalVector y ≤
                π.eval (n + p + L) := by
  obtain ⟨π, hπ⟩ :=
    mixed_integer_hull_vertex_encoding_bound
  refine ⟨π, ?_⟩
  intro m n p A G b L hA hG hb hfeasible
  -- Apply the uniform encoding bound to a vertex of the mixed-integer hull.
  obtain ⟨xy, hxy⟩ :=
    nonnegativeMixedIntegerHull_extremePoints_nonempty A G b hfeasible
  have hxyCanonical :
      xy ∈ (convexHull ℝ (rationalMixedIntegerLinearSet A G b)).extremePoints ℝ := by
    rwa [rationalMixedIntegerLinearSet_eq_mixed_integer_points]
  obtain ⟨x, y, hxyRepresentation, hsize⟩ :=
    hπ A G b L hA hG hb xy hxyCanonical
  refine ⟨x, y, ?_, hsize⟩
  -- Extremality places `xy` in the original feasible set, and its representation is the result.
  have hxyFeasible :
      xy ∈ mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b) :=
    extremePoints_convexHull_subset hxy
  simpa only [hxyRepresentation] using hxyFeasible

/-- The signed-variable matrix adjoining the negative of every column. -/
private def integerVariableSplitMatrix (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin (n + n)) ℚ :=
  fun i ↦ Fin.append (A i) (fun j ↦ -A i j)

/-- The difference between the two blocks of a signed-variable vector. -/
private def integerVariableDifference (u : Fin (n + n) → ℤ) : Fin n → ℤ :=
  fun j ↦ u (Fin.castAdd n j) - u (Fin.natAdd n j)

/-- The nonnegative positive and negative parts representing an integer vector. -/
private def integerVariableParts (x : Fin n → ℤ) : Fin (n + n) → ℤ :=
  Fin.append (fun j ↦ max 0 (x j)) (fun j ↦ max 0 (-x j))

/-- Subtracting the positive and negative parts recovers the original integer vector. -/
private lemma integerVariableDifference_parts (x : Fin n → ℤ) :
    integerVariableDifference (integerVariableParts x) = x := by
  -- Compute both blocks coordinatewise and use the standard positive/negative-parts identity.
  funext j
  rw [integerVariableDifference, integerVariableParts, Fin.append_left, Fin.append_right]
  simpa only [max_comm] using max_zero_sub_max_neg_zero_eq_self (x j)

/-- Both blocks of the positive/negative-parts representation are nonnegative. -/
private lemma integerVariableParts_nonnegative (x : Fin n → ℤ) :
    0 ≤ integerVariableParts x := by
  -- Split the joined index and use nonnegativity of `max 0` in each block.
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [integerVariableParts, Fin.append_left]
    exact le_max_left _ _
  · intro j
    rw [integerVariableParts, Fin.append_right]
    exact le_max_left _ _

/-- Negating the second block does not increase the entrywise rational encoding bound. -/
private lemma integerVariableSplitMatrix_encoding_le
    {A : Matrix (Fin m) (Fin n) ℚ} {L : ℕ}
    (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L) :
    ∀ i j, EncodingSize.rational (integerVariableSplitMatrix A i j) ≤ L := by
  -- Inspect the original and negated blocks separately.
  intro i j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [integerVariableSplitMatrix, Fin.append_left]
    exact hA i k
  · intro k
    rw [integerVariableSplitMatrix, Fin.append_right]
    simpa [EncodingSize.rational_eq] using hA i k

/-- The signed-variable matrix acts through the difference of its two variable blocks. -/
private lemma integerVariableSplitMatrix_mulVec
    (A : Matrix (Fin m) (Fin n) ℚ) (u : Fin (n + n) → ℤ) :
    (integerVariableSplitMatrix A).map (Rat.castHom ℝ) *ᵥ (fun k ↦ (u k : ℝ)) =
      A.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (integerVariableDifference u j : ℝ)) := by
  -- Split the matrix product into its two blocks and distribute the subtraction.
  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_add]
  simp only [Matrix.map_apply, integerVariableSplitMatrix, Fin.append_left,
    integerVariableDifference, Int.cast_sub]
  simp_rw [Fin.append_right]
  simp only [map_neg, neg_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The positive/negative-parts representation of a feasible integer vector is feasible for the
nonnegative signed-variable system. -/
private lemma integerVariableParts_mem_nonnegativeSplit
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {x : Fin n → ℤ}
    (hx : Int.cast ∘ x ∈ rational_matrix_polyhedron A b) :
    ((fun k ↦ (integerVariableParts x k : ℝ)), (0 : Fin 0 → ℝ)) ∈
      mixed_integer_points (nonnegative_rational_mixed_polyhedron (integerVariableSplitMatrix A)
        (0 : Matrix (Fin m) (Fin 0) ℚ) b) := by
  -- Establish the inequalities and both nonnegativity conditions of the split system.
  rw [mem_mixed_integer_points_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_rational_mixed_polyhedron_iff, integerVariableSplitMatrix_mulVec]
    rw [mem_rational_matrix_polyhedron] at hx
    simpa [integerVariableDifference_parts] using! hx
  · intro k
    exact Int.cast_nonneg (integerVariableParts_nonnegative x k)
  · intro k
    exact Fin.elim0 k
  · rw [mem_mixed_integer_lattice_exists_iff]
    exact ⟨integerVariableParts x, rfl⟩

/-- The difference of the integer blocks of a feasible split point is feasible for the original
system. -/
private lemma integerVariableDifference_mem_of_split_mem
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {u : Fin (n + n) → ℤ} {y : Fin 0 → ℚ}
    (hu : ((fun k ↦ (u k : ℝ)), fun k ↦ (y k : ℝ)) ∈
      mixed_integer_points (nonnegative_rational_mixed_polyhedron (integerVariableSplitMatrix A)
        (0 : Matrix (Fin m) (Fin 0) ℚ) b)) :
    Int.cast ∘ integerVariableDifference u ∈ rational_matrix_polyhedron A b := by
  -- Forget nonnegativity and integrality, then rewrite the split matrix action.
  have hpolyhedron := (mem_mixed_integer_points_iff.mp hu).1.1
  rw [mem_rational_mixed_polyhedron_iff, integerVariableSplitMatrix_mulVec] at hpolyhedron
  rw [mem_rational_matrix_polyhedron]
  simpa using! hpolyhedron

/-- Encoding an integer difference costs no more than encoding its two operands separately. -/
private lemma integerEncoding_sub_le_add (a b : ℤ) :
    EncodingSize.integer (a - b) ≤ EncodingSize.integer a + EncodingSize.integer b := by
  -- Bound the absolute difference, then compare both summands with a common power of two.
  have habs : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
  have ha : a.natAbs < 2 ^ Nat.size a.natAbs := Nat.lt_size_self _
  have hb : b.natAbs < 2 ^ Nat.size b.natAbs := Nat.lt_size_self _
  have hpowA :
      2 ^ Nat.size a.natAbs ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowB :
      2 ^ Nat.size b.natAbs ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have habsLt :
      (a - b).natAbs < 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs + 1) := by
    calc
      (a - b).natAbs ≤ a.natAbs + b.natAbs := habs
      _ < 2 ^ Nat.size a.natAbs + 2 ^ Nat.size b.natAbs := Nat.add_lt_add ha hb
      _ ≤ 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) +
          2 ^ (Nat.size a.natAbs + Nat.size b.natAbs) := Nat.add_le_add hpowA hpowB
      _ = 2 ^ (Nat.size a.natAbs + Nat.size b.natAbs + 1) := by
        simp [pow_succ, Nat.mul_two]
  have hsize :
      Nat.size (a - b).natAbs ≤ Nat.size a.natAbs + Nat.size b.natAbs + 1 :=
    Nat.size_le.mpr habsLt
  simp only [EncodingSize.integer_eq]
  omega

/-- Taking the difference of two equal-length blocks does not increase their total integer encoding. -/
private lemma integerVector_difference_le (u : Fin (n + n) → ℤ) :
    EncodingSize.integerVector (integerVariableDifference u) ≤
      EncodingSize.integerVector u := by
  -- Sum the scalar difference bound and identify the two block sums with the joined vector.
  rw [EncodingSize.integerVector_eq_sum, EncodingSize.integerVector_eq_sum,
    Fin.sum_univ_add]
  simpa [integerVariableDifference, Finset.sum_add_distrib] using
    (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      integerEncoding_sub_le_add (u (Fin.castAdd n j)) (u (Fin.natAdd n j)))

/-- If the rational inequality system with matrix A and right-hand side b has an integral
solution and every coefficient of A and b has encoding size at most L, it has an integral
solution whose encoding size is bounded by a uniform polynomial in n + L, where n is the
number of variables. -/
theorem integer_feasibility_certificate_bound :
    ∃ π : Polynomial ℕ,
      ∀ {m n : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ L)
        (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
        (hfeas : ∃ x : Fin n → ℤ, Int.cast ∘ x ∈ rational_matrix_polyhedron A b),
        ∃ xbar : Fin n → ℤ,
          Int.cast ∘ xbar ∈ rational_matrix_polyhedron A b ∧
            EncodingSize.integerVector xbar ≤ π.eval (n + L) := by
  obtain ⟨π₀, hπ₀⟩ := mixed_integer_feasibility_certificate_bound
  refine ⟨π₀.comp (Polynomial.X + Polynomial.X), ?_⟩
  intro m n A b L hA hb hfeas
  obtain ⟨x, hx⟩ := hfeas
  -- Represent the original feasible point by nonnegative positive and negative parts.
  have hsplitFeasible :
      Set.Nonempty
        (mixed_integer_points (nonnegative_rational_mixed_polyhedron (integerVariableSplitMatrix A)
          (0 : Matrix (Fin m) (Fin 0) ℚ) b)) :=
    ⟨((fun k ↦ (integerVariableParts x k : ℝ)), (0 : Fin 0 → ℝ)),
      integerVariableParts_mem_nonnegativeSplit hx⟩
  have hzeroEncoding :
      ∀ i : Fin m, ∀ j : Fin 0,
        EncodingSize.rational ((0 : Matrix (Fin m) (Fin 0) ℚ) i j) ≤ L := by
    intro _ j
    exact Fin.elim0 j
  obtain ⟨u, y, huy, hcombined⟩ :=
    hπ₀ (integerVariableSplitMatrix A) (0 : Matrix (Fin m) (Fin 0) ℚ) b L
      (integerVariableSplitMatrix_encoding_le hA) hzeroEncoding hb hsplitFeasible
  refine ⟨integerVariableDifference u, integerVariableDifference_mem_of_split_mem huy, ?_⟩
  -- Transfer the certificate bound to the block difference and absorb doubling into the polynomial.
  have huSize : EncodingSize.integerVector u ≤ π₀.eval (n + n + L) := by
    simp only [Nat.add_zero] at hcombined
    omega
  calc
    EncodingSize.integerVector (integerVariableDifference u) ≤
        EncodingSize.integerVector u := integerVector_difference_le u
    _ ≤ π₀.eval (n + n + L) := huSize
    _ ≤ π₀.eval ((n + L) + (n + L)) :=
      Polynomial.monotone_nat_eval π₀ (by omega)
    _ = (π₀.comp (Polynomial.X + Polynomial.X)).eval (n + L) := by
      simp [Polynomial.eval_comp]

/-- Casting an integer vector to rationals adds one bit to the encoding of each coordinate. -/
private lemma rationalVector_intCast_encoding_eq (x : Fin n → ℤ) :
    EncodingSize.rationalVector (fun i ↦ (x i : ℚ)) =
      EncodingSize.integerVector x + n := by
  -- Expand both vector encodings and compare the corresponding coordinates.
  simp [EncodingSize.rationalVector_eq_sum, EncodingSize.integerVector_eq_sum,
    EncodingSize.rational_eq, EncodingSize.integer_eq, Rat.num_intCast, Rat.den_intCast,
    Nat.size_one, Finset.sum_add_distrib]

/-- The recession cone of a nonempty nonnegative rational mixed polyhedron is the
nonnegative homogeneous system obtained by setting its right-hand side to zero. -/
private lemma mem_recessionCone_nonnegativeRationalMixedPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    (hP : (nonnegative_rational_mixed_polyhedron A G b).Nonempty)
    {r : MixedRealPoint n p} :
    r ∈ _root_.recessionCone ℝ (nonnegative_rational_mixed_polyhedron A G b) ↔
      (A.map (Rat.castHom ℝ)).mulVec r.1 + (G.map (Rat.castHom ℝ)).mulVec r.2 ≤ 0 ∧
        0 ≤ r.1 ∧ 0 ≤ r.2 := by
  rw [mem_recessionCone_iff]
  constructor
  · intro hr
    rcases hP with ⟨xy, hxy⟩
    have hxySpec := nonnegative_rational_mixed_polyhedron_mem_iff.mp hxy
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_contra hi
      have hiPos :
          0 < ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i := lt_of_not_ge hi
      let t : ℝ :=
        ((b i : ℝ) -
            ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i + 1) /
          ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i
      have ht : 0 ≤ t := by
        dsimp [t]
        refine div_nonneg ?_ hiPos.le
        exact add_nonneg (sub_nonneg.mpr (hxySpec.1 i)) zero_le_one
      have htranslated :=
        nonnegative_rational_mixed_polyhedron_mem_iff.mp (hr hxy t ht)
      have hrow := htranslated.1 i
      have htMul :
          t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i =
          (b i : ℝ) -
            ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i + 1 := by
        dsimp [t]
        exact div_mul_cancel₀ _ hiPos.ne'
      have hrow' :
          ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i +
            t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
              (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ (b i : ℝ) := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, mul_add,
          add_assoc, add_left_comm, add_comm] using hrow
      linarith
    · intro i
      by_contra hi
      have hri : r.1 i < 0 := lt_of_not_ge hi
      let t : ℝ := (xy.1 i + 1) / (-r.1 i)
      have ht : 0 ≤ t := div_nonneg (add_nonneg (hxySpec.2.1 i) zero_le_one) (neg_nonneg.mpr hri.le)
      have htranslated :=
        (nonnegative_rational_mixed_polyhedron_mem_iff.mp (hr hxy t ht)).2.1 i
      have hcoord : (xy + t • r).1 i = -1 := by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [t]
        field_simp [hri.ne]
        ring
      rw [hcoord] at htranslated
      norm_num at htranslated
    · intro j
      by_contra hj
      have hrj : r.2 j < 0 := lt_of_not_ge hj
      let t : ℝ := (xy.2 j + 1) / (-r.2 j)
      have ht : 0 ≤ t := div_nonneg (add_nonneg (hxySpec.2.2 j) zero_le_one) (neg_nonneg.mpr hrj.le)
      have htranslated :=
        (nonnegative_rational_mixed_polyhedron_mem_iff.mp (hr hxy t ht)).2.2 j
      have hcoord : (xy + t • r).2 j = -1 := by
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [t]
        field_simp [hrj.ne]
        ring
      rw [hcoord] at htranslated
      norm_num at htranslated
  · rintro ⟨hrSystem, hrx, hry⟩ xy hxy t ht
    have hxySpec := nonnegative_rational_mixed_polyhedron_mem_iff.mp hxy
    rw [nonnegative_rational_mixed_polyhedron_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hscaled :
          t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
            (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht (hrSystem i)
      have hsum :
          ((A.map (Rat.castHom ℝ)).mulVec xy.1 +
              (G.map (Rat.castHom ℝ)).mulVec xy.2) i +
            t * ((A.map (Rat.castHom ℝ)).mulVec r.1 +
              (G.map (Rat.castHom ℝ)).mulVec r.2) i ≤ (b i : ℝ) := by
        linarith [hxySpec.1 i]
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, mul_add,
        add_assoc, add_left_comm, add_comm] using hsum
    · intro i
      exact add_nonneg (hxySpec.2.1 i) (mul_nonneg ht (hrx i))
    · intro j
      exact add_nonneg (hxySpec.2.2 j) (mul_nonneg ht (hry j))

/-- Every extreme recession ray of the flattened nonnegative mixed-integer hull has a
positive rational rescaling with encoding size uniformly polynomial in the total dimension
and the entrywise encoding bound on the constraint matrices. -/
private theorem flattenedMixedHull_extremeRay_encoding_bound :
    ∃ πr : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i j, EncodingSize.rational (G i j) ≤ L)
        (hS : (rationalMixedIntegerLinearSet A G b).Nonempty)
        (r : Fin (n + p) → ℝ),
        IsExtremeRayOfPolyhedron
            (Fin.appendEquiv n p ''
              convexHull ℝ (rationalMixedIntegerLinearSet A G b)) r →
          ∃ t : ℝ, 0 < t ∧ ∃ rq : Fin (n + p) → ℚ,
            (fun k ↦ (rq k : ℝ)) = t • r ∧
              EncodingSize.rationalVector rq ≤ πr.eval (n + p + L + 3) := by
  obtain ⟨πr, hπr⟩ := rational_extreme_rays_have_polynomially_bounded_rescaled_encoding_size
  refine ⟨πr, ?_⟩
  intro m n p A G b L hA hG hS r hr
  let Q := nonnegative_rational_mixed_polyhedron A G b
  let H := convexHull ℝ (rationalMixedIntegerLinearSet A G b)
  have hS' : (mixed_integer_points Q).Nonempty := by
    rwa [rationalMixedIntegerLinearSet_eq_mixed_integer_points] at hS
  have hQNonempty : Q.Nonempty := by
    rcases hS' with ⟨xy, hxy⟩
    exact ⟨xy, (mem_mixed_integer_points_iff.mp hxy).1⟩
  have hQrat : is_rational_mixed_polyhedron Q := by
    exact nonnegative_rational_mixed_polyhedron_is_rational_mixed_polyhedron A G b
  have hrecMixed : _root_.recessionCone ℝ H = _root_.recessionCone ℝ Q := by
    dsimp [H]
    rw [rationalMixedIntegerLinearSet_eq_mixed_integer_points]
    exact mixed_integer_hull_recessionCone_eq Q hQrat hS'
  let M := nonnegativeMixedFlatMatrix A G
  have hflatRhs : nonnegativeMixedFlatRhs (0 : Fin m → ℚ) =
      (0 : Fin (m + (n + p)) → ℚ) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp [nonnegativeMixedFlatRhs]
  have hcastZero (k : ℕ) : (fun i : Fin k ↦ (((0 : Fin k → ℚ) i) : ℝ)) = 0 := by
    funext i
    simp
  have hrecFlat :
      _root_.recessionCone ℝ (Fin.appendEquiv n p '' H) =
        rational_matrix_polyhedron M 0 := by
    ext u
    let d : MixedRealPoint n p := (Fin.appendEquiv n p).symm u
    have hud : Fin.appendEquiv n p d = u := (Fin.appendEquiv n p).apply_symm_apply u
    rw [← hud, mem_recessionCone_flatten_iff, hrecMixed,
      mem_recessionCone_nonnegativeRationalMixedPolyhedron_iff hQNonempty]
    have hmem := memNonnegativeMixedFlatPolyhedron_iff
      (A := A) (G := G) (b := 0) (u := Fin.appendEquiv n p d)
    rw [hflatRhs, Equiv.symm_apply_apply, nonnegative_rational_mixed_polyhedron_mem_iff]
      at hmem
    simpa only [M, hcastZero] using hmem.symm
  have hrecMatrix :
      _root_.recessionCone ℝ (rational_matrix_polyhedron M 0) =
        rational_matrix_polyhedron M 0 := by
    have hz : (primal_feasible_region (M.map (Rat.castHom ℝ))
        (fun i ↦ (((0 : Fin (m + (n + p)) → ℚ) i) : ℝ))).Nonempty := by
      refine ⟨0, ?_⟩
      intro i
      simp [Matrix.mulVec_zero]
    change _root_.recessionCone ℝ (primal_feasible_region (M.map (Rat.castHom ℝ))
      (fun i ↦ (((0 : Fin (m + (n + p)) → ℚ) i) : ℝ))) = _
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set _ _ hz]
    unfold rational_matrix_polyhedron primal_feasible_region
    rw [hcastZero]
  have hr' : IsExtremeRayOfPolyhedron (rational_matrix_polyhedron M 0) r := by
    apply isExtremeRayOfPolyhedron_iff.mpr
    rw [hrecMatrix, ← hrecFlat]
    exact isExtremeRayOfPolyhedron_iff.mp hr
  have hzero :
      ∀ i : Fin (m + (n + p)), EncodingSize.rational ((0 : Fin (m + (n + p)) → ℚ) i) ≤ L + 3 := by
    intro i
    simp [EncodingSize.rational_eq]
  obtain ⟨t, ht, rq, hrq, hsize⟩ :=
    hπr M 0 (L + 3)
      (nonnegativeMixedFlatMatrix_encoding_le hA hG) hzero r hr'
  refine ⟨t, ht, rq, hrq, ?_⟩
  simpa [Nat.add_assoc] using hsize

/-- One point of a polyhedron outside the affine hull of a facet completes the
affine span, including when the polyhedron is not full-dimensional. -/
private theorem affineSpan_insert_eq_of_facet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F P : Set E} (hf : IsFacetOf P F) {x : E}
    (hx : x ∈ P) (hout : x ∉ affineSpan ℝ F) :
    affineSpan ℝ (insert x F) = affineSpan ℝ P := by
  obtain ⟨hFNonempty, hFExposed, hcodim⟩ := isFacetOf_iff.mp hf
  have hsub : affineSpan ℝ (insert x F) ≤ affineSpan ℝ P :=
    affineSpan_mono ℝ (Set.insert_subset hx hFExposed.subset)
  have hstrict : affineSpan ℝ F < affineSpan ℝ (insert x F) := by
    refine lt_of_le_of_ne (affineSpan_mono ℝ (Set.subset_insert x F)) ?_
    intro heq
    exact hout (heq ▸ (subset_affineSpan ℝ _ (Set.mem_insert x F)) : x ∈ affineSpan ℝ F)
  apply le_antisymm hsub
  by_contra h
  have hlt := lt_of_le_not_ge hsub h
  have h₁ := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hstrict (hFNonempty.affineSpan ℝ))
  have h₂ := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt ((Set.insert_nonempty x F).affineSpan ℝ))
  omega

/-- A bounded rational solution reproduces the values of the real functional on the
whole real span of the sampled rational rows, even when the rows are not a square basis. -/
private theorem exists_bounded_rational_functional_on_row_span :
    ∃ π : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ) (u : Fin n → ℝ) (_hd : n = 0 ∨ 0 < m)
      (_hu : (A.map (Rat.castHom ℝ)).mulVec u = fun i => (b i : ℝ)),
      ∃ q : Fin n → ℚ, EncodingSize.rationalVector q ≤
        π.eval (EncodingSize.rationalLinearSystemEncodingSize A b) ∧
        ∀ v ∈ Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).row),
          v ⬝ᵥ (fun j => (q j : ℝ)) = v ⬝ᵥ u := by
  obtain ⟨π, hπ⟩ := rational_linear_system_has_small_rational_solution
  refine ⟨π, ?_⟩
  intro m n A b u hd hu
  obtain ⟨q, hq, hs⟩ := hπ m n A b hd ⟨u, hu⟩
  refine ⟨q, hs, ?_⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    have hr := congrFun hq i
    have hc : (A.map (Rat.castHom ℝ)).mulVec (fun j => (q j : ℝ)) i = (b i : ℝ) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congrArg (fun t : ℚ => (t : ℝ)) hr
    exact hc.trans (congrFun hu i).symm
  | zero => simp
  | add x y hx hy ihx ihy => simp [add_dotProduct, ihx, ihy]
  | smul t x hx ih => simp [smul_dotProduct, ih]


/-- If the sampled rows span the lifted points of a polyhedron, replacing the exposing
functional by the small rational solution preserves its supporting halfspace and face. -/
private theorem exists_bounded_facet_certificate_of_spanning_rows :
    ∃ π : Polynomial ℕ, ∀ {E : Type*} {m n : ℕ} (P F : Set E) (lift : E → Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (u : Fin n → ℝ)
    (_hd : n = 0 ∨ 0 < m)
    (_hu : (A.map (Rat.castHom ℝ)).mulVec u = fun i => (b i : ℝ))
    (_hspan : ∀ x ∈ P, lift x ∈ Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).row))
    (_hle : ∀ x ∈ P, lift x ⬝ᵥ u ≤ 0)
    (_hface : F = {x ∈ P | lift x ⬝ᵥ u = 0}),
    ∃ q : Fin n → ℚ, EncodingSize.rationalVector q ≤
      π.eval (EncodingSize.rationalLinearSystemEncodingSize A b) ∧
      (∀ x ∈ P, lift x ⬝ᵥ (fun j => (q j : ℝ)) ≤ 0) ∧
      F = {x ∈ P | lift x ⬝ᵥ (fun j => (q j : ℝ)) = 0} := by
  obtain ⟨π, hπ⟩ := exists_bounded_rational_functional_on_row_span
  refine ⟨π, ?_⟩
  intro E m n P F lift A b u hd hu hspan hle hface
  obtain ⟨q, hsize, hagree⟩ := hπ A b u hd hu
  refine ⟨q, hsize, fun x hx => (hagree _ (hspan x hx)).le.trans (hle x hx), ?_⟩
  rw [hface]
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, (hagree _ (hspan x hx)).trans h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, (hagree _ (hspan x hx)).symm.trans h⟩

set_option maxHeartbeats 1500000 in
/-- Given `A ∈ ℚ^(m × n)`, `G ∈ ℚ^(m × p)`, and `b ∈ ℚ^m`, let
`S := {(x, y) ∈ ℤ^n × ℝ^p | A x + G y ≤ b, x ≥ 0, y ≥ 0}`. If the encoding size of every
coefficient of `(A, G, b)` is at most `L`, then every facet `F` of `conv(S)` is defined on
`conv(S)` by a rational inequality `c · x + d · y ≤ δ` whose coefficient vector and right-hand
side have encoding size uniformly polynomially bounded by `n + p` and `L`. -/
theorem mixed_integer_hull_facet_encoding_bound :
    ∃ π : Polynomial ℕ,
      ∀ {m n p : ℕ}
        (A : Matrix (Fin m) (Fin n) ℚ)
        (G : Matrix (Fin m) (Fin p) ℚ)
        (b : Fin m → ℚ)
        (L : ℕ)
        (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ L)
        (hG : ∀ i : Fin m, ∀ j : Fin p, EncodingSize.rational (G i j) ≤ L)
        (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
        (F : Set (MixedRealPoint n p))
        (hF : IsFacetOf (convexHull ℝ (rationalMixedIntegerLinearSet A G b)) F),
        ∃ c : Fin n → ℚ,
          ∃ d : Fin p → ℚ,
            ∃ δ : ℚ,
              (c ≠ 0 ∨ d ≠ 0) ∧
                (∀ xy : MixedRealPoint n p,
                  xy ∈ convexHull ℝ (rationalMixedIntegerLinearSet A G b) →
                    mixed_linear_objective
                        (fun i ↦ (c i : ℝ))
                        (fun j ↦ (d j : ℝ))
                        xy ≤
                      (δ : ℝ)) ∧
                F =
                  {xy | xy ∈ convexHull ℝ (rationalMixedIntegerLinearSet A G b) ∧
                    mixed_linear_objective
                        (fun i ↦ (c i : ℝ))
                        (fun j ↦ (d j : ℝ))
                        xy =
                      (δ : ℝ)} ∧
                EncodingSize.rationalVector c + EncodingSize.rationalVector d +
                  EncodingSize.rational δ ≤ π.eval (n + p + L) := by
  classical
  obtain ⟨πv, hπv⟩ :=
    mixed_integer_hull_vertex_encoding_bound
  obtain ⟨πr, hπr⟩ :=
    flattenedMixedHull_extremeRay_encoding_bound
  obtain ⟨πs, hπs⟩ := exists_bounded_facet_certificate_of_spanning_rows
  let bound : Polynomial ℕ := πv + Polynomial.X +
    πr.comp (Polynomial.X + Polynomial.C 3) + Polynomial.C 3
  let systemBound : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 2) * (bound + Polynomial.C 3)
  refine ⟨πs.comp systemBound, ?_⟩
  intro m n p A G b L hA hG hb F hF
  let P := convexHull ℝ (rationalMixedIntegerLinearSet A G b)
  let e := Fin.appendLinearEquiv n p
  let Q := e '' P
  let T := e '' F
  have hT : IsFacetOf Q T :=
    (isFacetOf_image_continuousLinearEquiv e.toContinuousLinearEquiv).1 hF
  obtain ⟨hFNonempty, hFExposed, _⟩ := isFacetOf_iff.mp hF
  obtain ⟨hTNonempty, hTExposed, hTDim⟩ := isFacetOf_iff.mp hT
  have hTP : T ⊆ Q := hTExposed.subset
  have hproper : T ≠ Q := by
    intro heq
    rw [heq] at hTDim
    omega
  have hS : (rationalMixedIntegerLinearSet A G b).Nonempty := by
    rcases hFNonempty with ⟨x, hx⟩
    by_contra hempty
    have hs : rationalMixedIntegerLinearSet A G b = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hempty
    have hxP := hFExposed.subset hx
    simpa [P, hs] using hxP
  have hQpoly : is_polyhedron Q := by
    have h := nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron A G b
    rw [← rationalMixedIntegerLinearSet_eq_mixed_integer_points] at h
    have hQrat : is_rational_polyhedron Q := by
      exact h
    rcases hQrat with ⟨k, M, rhs, hQ⟩
    exact ⟨k, M.map (Rat.castHom ℝ), fun i ↦ (rhs i : ℝ), hQ⟩
  have hQpointed : _root_.is_pointed ℝ Q := by
    apply isPointed_of_nonempty_of_nonnegative (hTNonempty.mono hTP)
    rintro _ ⟨xy, hxy, rfl⟩ i
    rw [show P = convexHull ℝ
      (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b)) from
      congrArg (convexHull ℝ) (rationalMixedIntegerLinearSet_eq_mixed_integer_points A G b)] at hxy
    obtain ⟨hx, hy⟩ := nonnegativeMixedIntegerHull_nonnegative hxy
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [e, Fin.appendLinearEquiv_apply, Fin.appendEquiv] using hx j
    · simpa [e, Fin.appendLinearEquiv_apply, Fin.appendEquiv] using hy j
  obtain ⟨f, hf⟩ := hTExposed hTNonempty
  obtain ⟨x₀, hx₀⟩ := hTNonempty
  let a := f x₀
  have hx₀max : ∀ x ∈ Q, f x ≤ a := (hf ▸ hx₀).2
  have hTcut : T = {x ∈ Q | f x = a} := by
    rw [hf]
    ext x
    change (x ∈ Q ∧ ∀ y ∈ Q, f y ≤ f x) ↔ (x ∈ Q ∧ f x = a)
    exact and_congr_right fun hx ↦
      ⟨fun h ↦ (hx₀max x hx).antisymm (h x₀ (hTP hx₀)),
        fun h y hy ↦ h.symm ▸ hx₀max y hy⟩
  let d := n + p
  let flatLift := Fin.appendLinearEquiv d 1
  let liftRow (x : Fin d → ℝ) (t : ℝ) := flatLift (x, fun _ ↦ t)
  let lift (x : Fin d → ℝ) := liftRow x 1
  let castRow (v : Fin (d + 1) → ℚ) : Fin (d + 1) → ℝ := fun j ↦ (v j : ℝ)
  let weights : Fin (d + 1) → ℝ :=
    Fin.append (fun i : Fin d ↦ f (Pi.single i 1)) (fun _ : Fin 1 ↦ -a)
  have hrowSlack (x : Fin d → ℝ) (t : ℝ) :
      liftRow x t ⬝ᵥ weights = f x - t * a := by
    have hf : ∑ i : Fin d, x i * f (Pi.single i 1) = f x := by
      calc
        _ = ∑ i : Fin d, f (Pi.single i (x i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsingle : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
            simpa using (Pi.single_smul' i (x i) (1 : ℝ))
          rw [hsingle, map_smul, smul_eq_mul]
        _ = f x := by rw [← map_sum, Finset.univ_sum_single]
    simpa [liftRow, flatLift, Fin.appendLinearEquiv_apply, Fin.appendEquiv, weights,
      dotProduct, Fin.sum_univ_add, sub_eq_add_neg] using
        congrArg (fun z : ℝ ↦ z - t * a) hf
  have hle (x : Fin d → ℝ) (hx : x ∈ Q) : lift x ⬝ᵥ weights ≤ 0 := by
    rw [show lift x = liftRow x 1 from rfl, hrowSlack, one_mul]
    exact sub_nonpos.mpr (hx₀max x hx)
  have hface : T = {x ∈ Q | lift x ⬝ᵥ weights = 0} := by
    ext x
    rw [hTcut]
    change (x ∈ Q ∧ f x = a) ↔ (x ∈ Q ∧ liftRow x 1 ⬝ᵥ weights = 0)
    rw [hrowSlack, one_mul, sub_eq_zero]
  have hrec (r : Fin d → ℝ) (hr : r ∈ _root_.recessionCone ℝ Q) :
      liftRow r 0 ⬝ᵥ weights ≤ 0 := by
    have hx : x₀ + (1 : ℝ) • r ∈ Q := (mem_recessionCone_iff.mp hr) (hTP hx₀) 1 zero_le_one
    have hh := hx₀max _ hx
    have hz : liftRow x₀ 1 ⬝ᵥ weights = 0 := (hface ▸ hx₀).2
    rw [hrowSlack, one_mul] at hz
    rw [hrowSlack, zero_mul, sub_zero]
    simp only [one_smul, map_add] at hh
    linarith
  let K := bound.eval (d + L)
  let vertexRows : Set (Fin (d + 1) → ℚ) :=
    {v | EncodingSize.rationalVector v ≤ K ∧ ∃ x ∈ Q.extremePoints ℝ, castRow v = lift x}
  let rayRows : Set (Fin (d + 1) → ℚ) :=
    {v | EncodingSize.rationalVector v ≤ K ∧ ∃ r ∈ _root_.recessionCone ℝ Q, castRow v = liftRow r 0}
  let rows := vertexRows ∪ rayRows
  have hrowSize (v : Fin d → ℚ) (s : ℚ) :
      EncodingSize.rationalVector (Fin.append v (fun _ : Fin 1 ↦ s)) =
        EncodingSize.rationalVector v + EncodingSize.rational s := by
    simp [EncodingSize.rationalVector_eq_sum, Fin.sum_univ_add]
  have hrowCast (v : Fin d → ℚ) (s : ℚ) :
      castRow (Fin.append v (fun _ : Fin 1 ↦ s)) =
        liftRow (fun i ↦ (v i : ℝ)) (s : ℝ) := by
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;>
      simp [castRow, liftRow, flatLift, Fin.appendLinearEquiv_apply, Fin.appendEquiv]
  have hvert (x : Fin d → ℝ) (hx : x ∈ Q.extremePoints ℝ) :
      ∃ v ∈ vertexRows, castRow v = lift x := by
    change x ∈ (e '' P).extremePoints ℝ at hx
    rw [← image_extremePoints e P] at hx
    obtain ⟨xy, hxy, rfl⟩ := hx
    obtain ⟨z, y, hxyEq, hs⟩ := hπv A G b L hA hG hb xy hxy
    let v : Fin d → ℚ := Fin.append (fun i : Fin n ↦ (z i : ℚ)) y
    have hvEq : castRow (Fin.append v (fun _ : Fin 1 ↦ 1)) = lift (e xy) := by
      rw [hrowCast, Rat.cast_one, hxyEq]
      congr 1
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;>
        simp [v, e, Fin.appendLinearEquiv_apply, Fin.appendEquiv]
    have hvSize : EncodingSize.rationalVector (Fin.append v (fun _ : Fin 1 ↦ 1)) ≤ K := by
      rw [hrowSize]
      have hv : EncodingSize.rationalVector v =
          EncodingSize.integerVector z + n + EncodingSize.rationalVector y := by
        have hvSplit : EncodingSize.rationalVector v =
            EncodingSize.rationalVector (fun i : Fin n ↦ (z i : ℚ)) +
              EncodingSize.rationalVector y := by
          simp only [v, EncodingSize.rationalVector_eq_sum]
          rw [Fin.sum_univ_add]
          simp
        rw [hvSplit, rationalVector_intCast_encoding_eq]
      rw [hv]
      have hK : K = πv.eval (d + L) + (d + L) + πr.eval (d + L + 3) + 3 := by
        simp [K, bound, Polynomial.eval_comp]
      rw [hK]
      have hone : EncodingSize.rational 1 = 3 := by decide
      rw [hone]
      change EncodingSize.integerVector z + EncodingSize.rationalVector y ≤ πv.eval (d + L) at hs
      dsimp [d] at *
      omega
    exact ⟨_, ⟨hvSize, e xy, by rw [← image_extremePoints e P]; exact ⟨xy, hxy, rfl⟩, hvEq⟩, hvEq⟩
  have hray (r : Fin d → ℝ) (hr : IsExtremeRayOfPolyhedron Q r) :
      ∃ t : ℝ, 0 < t ∧ ∃ v ∈ rayRows, castRow v = liftRow (t • r) 0 := by
    obtain ⟨t, ht, v, hv, hs⟩ := hπr A G b L hA hG hS r hr
    have hvEq : castRow (Fin.append v (fun _ : Fin 1 ↦ 0)) = liftRow (t • r) 0 := by
      rw [hrowCast, Rat.cast_zero, hv]
    have hvSize : EncodingSize.rationalVector (Fin.append v (fun _ : Fin 1 ↦ 0)) ≤ K := by
      rw [hrowSize]
      have hK : K = πv.eval (d + L) + (d + L) + πr.eval (d + L + 3) + 3 := by
        simp [K, bound, Polynomial.eval_comp]
      rw [hK]
      have hzero : EncodingSize.rational 0 = 2 := by decide
      rw [hzero]
      change EncodingSize.rationalVector v ≤ πr.eval (d + L + 3) at hs
      omega
    exact ⟨t, ht, _, ⟨hvSize, t • r,
      smul_mem_recessionCone (isExtremeRayOfPolyhedron_mem_recessionCone hr) ht.le, hvEq⟩, hvEq⟩
  have hnonpos (v : Fin (d + 1) → ℚ) (hv : v ∈ rows) :
      castRow v ⬝ᵥ weights ≤ 0 := by
    rcases hv with (⟨_, x, hx, heq⟩ | ⟨_, r, hr, heq⟩)
    · rw [heq]; exact hle x (extremePoints_subset hx)
    · rw [heq]; exact hrec r hr
  let tight := {v ∈ rows | castRow v ⬝ᵥ weights = 0}
  -- Lift vertex combinations with last coordinate one and recession sums with last coordinate zero.
  have hdecompose (x : Fin d → ℝ) (hx : x ∈ Q) :
      ∃ (ι : Type) (_ : Fintype ι) (s : ℕ)
        (v : ι → Fin (d + 1) → ℚ) (r : Fin s → Fin (d + 1) → ℚ)
        (α : ι → ℝ) (β : Fin s → ℝ),
        (∀ i, v i ∈ vertexRows) ∧ (∀ j, r j ∈ rayRows) ∧
        (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ ∑ i, α i = 1 ∧
        lift x = (∑ i, α i • castRow (v i)) + ∑ j, β j • castRow (r j) := by
    obtain ⟨z, V, hV, -, hz, -, s, rays, hrays, -, -, β, hβ, hxEq⟩ :=
      exists_vertex_convex_combination_add_extreme_ray_conic_combination hQpoly hQpointed hx
    obtain ⟨ι, _, α, vtx, hα, hαsum, hvtx, hzEq⟩ :=
      mem_convexHull_iff_exists_fintype.mp hz
    choose v hv hveq using fun i ↦ hvert (vtx i) (hV (hvtx i))
    choose t ht r hr hreq using fun j ↦ hray (rays j) (hrays j)
    refine ⟨ι, inferInstance, s, v, r, α, fun j ↦ β j / t j, hv, hr, hα,
      fun j ↦ div_nonneg (hβ j) (ht j).le, hαsum, ?_⟩
    simp only [hveq, hreq, lift, liftRow, ← map_smul, ← map_sum, ← map_add]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
      rw [hzEq, hxEq]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_smul, div_mul_cancel₀ _ (ht j).ne']
    · funext k
      simpa [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply] using hαsum.symm
  -- At a point of the facet, every generator with positive weight has zero slack.
  let W := Submodule.span ℝ (castRow '' tight)
  have htightDecomp (x : Fin d → ℝ) (hx : x ∈ T) :
      lift x ∈ W ∧ ∃ v ∈ tight, v ∈ vertexRows := by
    obtain ⟨ι, _, s, v, r, α, β, hv, hr, hα, hβ, hαsum, heq⟩ :=
      hdecompose x (hTP hx)
    have hsum := (hface ▸ hx).2
    rw [heq] at hsum
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at hsum
    have hαneg (i : ι) : α i * (castRow (v i) ⬝ᵥ weights) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hα i) (hnonpos _ (Or.inl (hv i)))
    have hβneg (j : Fin s) : β j * (castRow (r j) ⬝ᵥ weights) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hβ j) (hnonpos _ (Or.inr (hr j)))
    have hvzero : ∑ i, α i * (castRow (v i) ⬝ᵥ weights) = 0 := by
      have h₁ := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hαneg i
      have h₂ := Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hβneg j
      linarith
    have hrzero : ∑ j, β j * (castRow (r j) ⬝ᵥ weights) = 0 := by linarith
    have hvtight (i : ι) (hi : α i ≠ 0) : v i ∈ tight :=
      ⟨Or.inl (hv i), (mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hαneg k)).1 hvzero i
          (Finset.mem_univ i))).resolve_left hi⟩
    have hrtight (j : Fin s) (hj : β j ≠ 0) : r j ∈ tight :=
      ⟨Or.inr (hr j), (mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hβneg k)).1 hrzero j
          (Finset.mem_univ j))).resolve_left hj⟩
    refine ⟨?_, ?_⟩
    · rw [heq]
      apply W.add_mem
      · apply W.sum_mem
        intro i hi
        by_cases hz : α i = 0
        · simp [hz]
        · exact W.smul_mem _ (Submodule.subset_span ⟨v i, hvtight i hz, rfl⟩)
      · apply W.sum_mem
        intro j hj
        by_cases hz : β j = 0
        · simp [hz]
        · exact W.smul_mem _ (Submodule.subset_span ⟨r j, hrtight j hz, rfl⟩)
    · have hpos : ∃ i, α i ≠ 0 := by
        by_contra! hn
        simp [hn] at hαsum
      obtain ⟨i, hi⟩ := hpos
      exact ⟨v i, hvtight i hi, hv i⟩
  obtain ⟨v₀, hv₀tight, _, x₁, hx₁, hv₀⟩ := (htightDecomp x₀ hx₀).2
  have hx₁Q := extremePoints_subset hx₁
  have hx₁T : x₁ ∈ T := by
    rw [hface]
    exact ⟨hx₁Q, hv₀ ▸ hv₀tight.2⟩
  have htranslate (r : Fin d → ℝ) :
      lift (x₁ + r) = lift x₁ + liftRow r 0 := by
    simp [lift, liftRow, ← map_add, Pi.zero_def]
  have hW : W = Submodule.span ℝ (lift '' T) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨v, hv, rfl⟩
      rcases hv.1 with (⟨_, x, hx, heq⟩ | ⟨_, r, hr, heq⟩)
      · rw [heq]
        apply Submodule.subset_span
        exact ⟨x, hface.symm ▸ ⟨extremePoints_subset hx, heq ▸ hv.2⟩, rfl⟩
      · have hxQ : x₁ + r ∈ Q := by
          simpa only [one_smul] using (mem_recessionCone_iff.mp hr) hx₁Q 1 zero_le_one
        have hxT : x₁ + r ∈ T := by
          rw [hface]
          refine ⟨hxQ, ?_⟩
          rw [htranslate, add_dotProduct]
          have h₁ := (hface ▸ hx₁T).2
          rw [h₁, ← heq, hv.2, add_zero]
        rw [heq, ← add_sub_cancel_left (lift x₁) (liftRow r 0), ← htranslate]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, hxT, rfl⟩)
          (Submodule.subset_span ⟨_, hx₁T, rfl⟩)
    · exact Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact (htightDecomp x hx).1)
  obtain ⟨v₁, hv₁, hv₁lt⟩ : ∃ v ∈ rows, castRow v ⬝ᵥ weights < 0 := by
    by_contra! hn
    apply hproper (Set.Subset.antisymm hTP ?_)
    intro x hx
    have hzero (v : Fin (d + 1) → ℚ) (hv : v ∈ rows) :
        castRow v ⬝ᵥ weights = 0 := (hnonpos v hv).antisymm (hn v hv)
    obtain ⟨ι, _, s, v, r, α, β, hv, hr, -, -, -, heq⟩ := hdecompose x hx
    rw [hface]
    refine ⟨hx, ?_⟩
    simp [heq, add_dotProduct, sum_dotProduct, smul_dotProduct,
      fun i ↦ hzero (v i) (Or.inl (hv i)), fun j ↦ hzero (r j) (Or.inr (hr j))]
  -- A strict generator and a basis of the tight rows span all lifts of the hull.
  let Wplus := Submodule.span ℝ (insert (castRow v₁) (castRow '' tight))
  have hWle : W ≤ Wplus := Submodule.span_mono (Set.subset_insert _ _)
  have hv₁span : castRow v₁ ∈ Wplus := Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨y, hy, hyspan, hylt⟩ :
      ∃ y ∈ Q, lift y ∈ Wplus ∧ lift y ⬝ᵥ weights < 0 := by
    rcases hv₁ with (⟨_, y, hy, heq⟩ | ⟨_, r, hr, heq⟩)
    · exact ⟨y, extremePoints_subset hy, heq ▸ hv₁span, heq ▸ hv₁lt⟩
    · have hy : x₁ + r ∈ Q := by
        simpa only [one_smul] using (mem_recessionCone_iff.mp hr) hx₁Q 1 zero_le_one
      have hxspan : lift x₁ ∈ Wplus := hWle (htightDecomp x₁ hx₁T).1
      refine ⟨_, hy, ?_, ?_⟩
      · rw [htranslate, ← heq]
        exact Wplus.add_mem hxspan hv₁span
      · have hzero : lift x₁ ⬝ᵥ weights = 0 := (hface ▸ hx₁T).2
        rw [htranslate, add_dotProduct, hzero, zero_add, ← heq]
        exact hv₁lt
  let liftAffine : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
    (flatLift.toLinearMap.comp (LinearMap.inl ℝ (Fin d → ℝ) (Fin 1 → ℝ))).toAffineMap +
      AffineMap.const ℝ (Fin d → ℝ) (liftRow 0 1)
  have hliftAffine (x : Fin d → ℝ) : liftAffine x = lift x := by
    change flatLift (x, 0) + flatLift (0, fun _ ↦ 1) = flatLift (x, fun _ ↦ 1)
    rw [← map_add]
    congr 1
    simp
  let slack : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v ⬝ᵥ weights
      map_add' := fun x y ↦ add_dotProduct x y weights
      map_smul' := fun t x ↦ by simp [smul_dotProduct, smul_eq_mul] }
  have hyout : y ∉ affineSpan ℝ T := by
    have hsub : affineSpan ℝ T ≤ (LinearMap.ker slack).toAffineSubspace.comap liftAffine :=
      affineSpan_le.2 (by
        intro x hx
        change slack (liftAffine x) = 0
        rw [hliftAffine]
        exact (hface ▸ hx).2)
    intro h
    have hz : slack (liftAffine y) = 0 := hsub h
    rw [hliftAffine] at hz
    exact hylt.ne hz
  have hspan (x : Fin d → ℝ) (hx : x ∈ Q) : lift x ∈ Wplus := by
    have hsub : affineSpan ℝ (insert y T) ≤ Wplus.toAffineSubspace.comap liftAffine :=
      affineSpan_le.2 (by
        intro z hz
        change liftAffine z ∈ Wplus
        rw [hliftAffine]
        rcases hz with (rfl | hz)
        · exact hyspan
        · apply hWle
          rw [hW]
          exact Submodule.subset_span ⟨z, hz, rfl⟩)
    rw [affineSpan_insert_eq_of_facet hT hy hyout] at hsub
    have h : liftAffine x ∈ Wplus := hsub (subset_affineSpan ℝ Q hx)
    rwa [hliftAffine] at h
  obtain ⟨basisRows, hbsub, hbspan, hbLI⟩ :=
    exists_linearIndependent ℝ (castRow '' tight)
  let basisFinset := hbLI.setFinite.toFinset
  let k := basisFinset.card
  have hbmem (i : Fin k) : ((basisFinset.equivFin.symm i : basisFinset) :
      Fin (d + 1) → ℝ) ∈ basisRows :=
    hbLI.setFinite.mem_toFinset.mp (basisFinset.equivFin.symm i).property
  choose rationalRow hrowTight hrowEq using
    fun i ↦ hbsub (hbmem i)
  have hcard : k ≤ d + 1 := by
    have h : LinearIndependent ℝ (fun z : basisFinset ↦ (z : Fin (d + 1) → ℝ)) := by
      let incl : basisFinset → basisRows := fun z ↦ ⟨z, hbLI.setFinite.mem_toFinset.mp z.2⟩
      exact hbLI.comp incl (fun a b hab ↦ Subtype.ext (congrArg (fun r : basisRows => (r : Fin (d + 1) → ℝ)) hab))
    simpa [k, Module.finrank_pi] using h.finset_card_le_finrank
  let M : Matrix (Fin (k + 1)) (Fin (d + 1)) ℚ := Fin.snoc rationalRow v₁
  let rhs : Fin (k + 1) → ℚ := Fin.snoc 0 (-1)
  -- Normalization makes the last sampled row have slack −1.
  let scale := -(castRow v₁ ⬝ᵥ weights)⁻¹
  have hscale : 0 < scale := neg_pos.mpr (inv_lt_zero'.mpr hv₁lt)
  let u := scale • weights
  have hrowSpan : Wplus ≤ Submodule.span ℝ (Set.range (M.map (Rat.castHom ℝ)).row) := by
    apply Submodule.span_le.2
    intro v hv
    rcases hv with (rfl | hv)
    · exact Submodule.subset_span ⟨Fin.last k, by
        funext j
        change ((Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin (d + 1) → ℚ)
          rationalRow v₁ (Fin.last k) j : ℚ) : ℝ) = _
        rw [Fin.snoc_last]⟩
    · have hspanBasis : v ∈ Submodule.span ℝ basisRows := by
        rw [hbspan]
        exact Submodule.subset_span hv
      refine Submodule.span_le.2 ?_ hspanBasis
      intro z hz
      have hz' : z ∈ basisFinset := hbLI.setFinite.mem_toFinset.mpr hz
      let i := basisFinset.equivFin ⟨z, hz'⟩
      have hi : castRow (rationalRow i) = z := by
        simpa [i] using hrowEq i
      exact Submodule.subset_span ⟨i.castSucc, by
        rw [← hi]
        funext j
        change ((Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin (d + 1) → ℚ)
          rationalRow v₁ i.castSucc j : ℚ) : ℝ) = _
        rw [Fin.snoc_castSucc]⟩
  have hsystem : (M.map (Rat.castHom ℝ)).mulVec u = fun i ↦ (rhs i : ℝ) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change castRow (M (Fin.last k)) ⬝ᵥ u = (rhs (Fin.last k) : ℝ)
      simp only [M, rhs, Fin.snoc_last, Rat.cast_neg, Rat.cast_one, u, dotProduct_smul,
        smul_eq_mul, scale, neg_mul, inv_mul_cancel₀ hv₁lt.ne]
    · change castRow (M j.castSucc) ⬝ᵥ u = (rhs j.castSucc : ℝ)
      simp only [M, rhs, Fin.snoc_castSucc, Pi.zero_apply, Rat.cast_zero, u, dotProduct_smul,
        smul_eq_mul, (hrowTight j).2, mul_zero]
  have hnormalized : T = {x ∈ Q | lift x ⬝ᵥ u = 0} := by
    rw [hface]
    ext x
    simp [u, dotProduct_smul, smul_eq_mul, hscale.ne']
  have hnormalized_le (x : Fin d → ℝ) (hx : x ∈ Q) : lift x ⬝ᵥ u ≤ 0 := by
    rw [show u = scale • weights from rfl, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (hle x hx)
  obtain ⟨q, hqSize, hqle, hqface⟩ :=
    hπs Q T lift M rhs u (Or.inr (Nat.succ_pos k)) hsystem
      (fun x hx ↦ hrowSpan (hspan x hx)) hnormalized_le hnormalized
  have hMsize (i : Fin (k + 1)) : EncodingSize.rationalVector (M i) ≤ K := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [M, Fin.snoc_last]
      exact hv₁.elim (fun hv ↦ hv.1) (fun hv ↦ hv.1)
    · simp only [M, Fin.snoc_castSucc]
      exact (hrowTight j).1.elim (fun hv ↦ hv.1) (fun hv ↦ hv.1)
  have hrhssize (i : Fin (k + 1)) : EncodingSize.rational (rhs i) ≤ 3 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [rhs, Fin.snoc_last]
      decide
    · simp only [rhs, Fin.snoc_castSucc, Pi.zero_apply]
      decide
  have hsystemSize : EncodingSize.rationalLinearSystemEncodingSize M rhs ≤
      systemBound.eval (d + L) := by
    have hm : EncodingSize.rationalMatrix M ≤ (k + 1) * K := by
      rw [EncodingSize.rationalMatrix_eq_sum]
      calc
        _ ≤ ∑ _ : Fin (k + 1), K := Finset.sum_le_sum (fun i _ ↦ hMsize i)
        _ = _ := by simp
    have hb : EncodingSize.rationalVector rhs ≤ (k + 1) * 3 := by
      rw [EncodingSize.rationalVector_eq_sum]
      calc
        _ ≤ ∑ _ : Fin (k + 1), 3 := Finset.sum_le_sum (fun i _ ↦ hrhssize i)
        _ = _ := by simp
    calc
      EncodingSize.rationalLinearSystemEncodingSize M rhs ≤ (k + 1) * K + (k + 1) * 3 :=
        Nat.add_le_add hm hb
      _ = (k + 1) * (K + 3) := by rw [Nat.mul_add]
      _ ≤ (d + L + 2) * (K + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = systemBound.eval (d + L) := by simp [systemBound, K]
  let qx (i : Fin n) := q (Fin.castAdd 1 (Fin.castAdd p i))
  let qy (j : Fin p) := q (Fin.castAdd 1 (Fin.natAdd n j))
  let δ := -q (Fin.natAdd d 0)
  have hqeval (xy : MixedRealPoint n p) :
      lift (e xy) ⬝ᵥ castRow q =
        mixed_linear_objective (fun i ↦ (qx i : ℝ)) (fun j ↦ (qy j : ℝ)) xy - (δ : ℝ) := by
    simp [lift, liftRow, flatLift, e, castRow, Fin.appendLinearEquiv_apply, Fin.appendEquiv,
      dotProduct, Fin.sum_univ_add, mixed_linear_objective_def, qx, qy, δ, mul_comm]
    rw [Fin.sum_univ_add]
    simp [mul_comm]
  have hcut : F =
      {xy ∈ P | mixed_linear_objective (fun i ↦ (qx i : ℝ))
        (fun j ↦ (qy j : ℝ)) xy = (δ : ℝ)} := by
    ext xy
    have hmemF : xy ∈ F ↔ e xy ∈ T := by
      constructor
      · exact fun h ↦ ⟨xy, h, rfl⟩
      · rintro ⟨z, hz, heq⟩
        exact e.injective heq ▸ hz
    have hmemP : xy ∈ P ↔ e xy ∈ Q := by
      constructor
      · exact fun h ↦ ⟨xy, h, rfl⟩
      · rintro ⟨z, hz, heq⟩
        exact e.injective heq ▸ hz
    rw [hmemF, hqface]
    change (e xy ∈ Q ∧ lift (e xy) ⬝ᵥ castRow q = 0) ↔ _
    rw [hqeval, sub_eq_zero, ← hmemP]
    rfl
  have hnormal : qx ≠ 0 ∨ qy ≠ 0 := by
    by_contra! hn
    have hobj (xy : MixedRealPoint n p) :
        mixed_linear_objective (fun i ↦ (qx i : ℝ)) (fun j ↦ (qy j : ℝ)) xy = 0 := by
      simp [hn.1, hn.2, mixed_linear_objective_def]
    obtain ⟨xy, hxy⟩ := hFNonempty
    have hδ : (δ : ℝ) = 0 := ((hcut ▸ hxy).2.symm.trans (hobj xy))
    have heq : F = P := by simp [hcut, hobj, hδ]
    exact hproper (congrArg (fun V : Set (MixedRealPoint n p) ↦ e '' V) heq)
  refine ⟨qx, qy, δ, hnormal, ?_, hcut, ?_⟩
  · intro xy hxy
    have h := hqle (e xy) ⟨xy, hxy, rfl⟩
    rw [hqeval] at h
    exact sub_nonpos.mp h
  · have hsize : EncodingSize.rationalVector qx + EncodingSize.rationalVector qy +
        EncodingSize.rational δ = EncodingSize.rationalVector q := by
      rw [show EncodingSize.rational δ = EncodingSize.rational (q (Fin.natAdd d 0)) by
        simp only [δ, EncodingSize.rational_eq, Rat.den_neg_eq_den,
          Rat.num_neg_eq_neg_num, Int.natAbs_neg]]
      simp [EncodingSize.rationalVector_eq_sum, Fin.sum_univ_add, d, qx, qy]
    rw [hsize]
    exact hqSize.trans (by
      rw [Polynomial.eval_comp]
      exact Polynomial.monotone_nat_eval πs hsystemSize)
