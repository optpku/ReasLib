/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.LeastSquares
public import ReasLib.Algebra.BigOperators.FiniteSum
public import ReasLib.Data.Real.Positive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.EReal.Basic

/-!
# One-dimensional total variation

The first-difference matrix sends a finite real signal to its adjacent
differences. The total variation is the sum of their absolute values
and can be used as a penalty alongside quadratic data fidelity.
Partitioning the adjacent edges by parity expresses the scaled penalty
as a sum of two blocks, each involving disjoint pairs of coordinates.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 1.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}


/-- The one-dimensional first-difference matrix `D` whose `i`-th row encodes the forward
adjacent difference `x_i - x_(i+1)`. It maps `ℝ^n` to `ℝ^(n-1)`. -/
def one_dimensional_total_variation_difference_matrix :
    (n : ℕ) → Matrix (Fin (n - 1)) (Fin n) ℝ
  | 0 => fun i ↦ i.elim0
  | _ + 1 => fun i j ↦
      if j = i.castSucc then (1 : ℝ)
      else if j = i.succ then (-1 : ℝ)
      else 0

/-- Evaluating the finite-difference matrix gives the row formula for the forward adjacent
difference `x_i - x_(i+1)`. -/
@[simp] theorem one_dimensional_total_variation_difference_matrix_apply
    (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    one_dimensional_total_variation_difference_matrix (n + 1) i j =
      if j = i.castSucc then (1 : ℝ)
      else if j = i.succ then (-1 : ℝ)
      else 0 :=
  rfl

/-- The first-difference operator `D : ℝ^n → ℝ^(n-1)` for one-dimensional total variation
denoising, sending `x` to its forward adjacent differences. -/
def one_dimensional_total_variation_difference_operator (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (one_dimensional_total_variation_difference_matrix n).toEuclideanLin

/-- The finite-difference operator `D` is the Euclidean linear map attached to the matrix
`one_dimensional_total_variation_difference_matrix`. -/
@[simp] theorem one_dimensional_total_variation_difference_operator_eq
    (n : ℕ) :
    one_dimensional_total_variation_difference_operator n =
      (one_dimensional_total_variation_difference_matrix n).toEuclideanLin :=
  rfl

/-- The canonical adjoint operator `Dᵀ` is represented in Euclidean coordinates by the transpose
of the one-dimensional TV difference matrix. -/
@[simp] theorem one_dimensional_total_variation_difference_operator_adjoint_eq_transpose
    (n : ℕ) :
    (one_dimensional_total_variation_difference_operator n).adjoint = (one_dimensional_total_variation_difference_matrix n).transpose.toEuclideanLin := by
  simpa [one_dimensional_total_variation_difference_operator] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
      (one_dimensional_total_variation_difference_matrix n)).symm

/-- Summing the two nonzero entries in an adjacent-difference matrix row gives the
difference between the corresponding coordinates. -/
private theorem one_dimensional_total_variation_difference_row_sum
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (∑ j : Fin (n + 1),
      (if j = i.castSucc then (1 : ℝ) else if j = i.succ then (-1 : ℝ) else 0) * x.ofLp j) =
        x.ofLp i.castSucc - x.ofLp i.succ := by
  -- Split the row sum into the left-endpoint and right-endpoint singleton contributions.
  have hcast_ne : i.castSucc ≠ i.succ := by
    exact ne_of_lt i.castSucc_lt_succ
  have hsucc_ne : i.succ ≠ i.castSucc := by
    exact ne_of_gt i.castSucc_lt_succ
  have hsplit :
      (∑ j : Fin (n + 1),
        (if j = i.castSucc then (1 : ℝ) else if j = i.succ then (-1 : ℝ) else 0) * x.ofLp j) =
        ((∑ j : Fin (n + 1), if j = i.castSucc then x.ofLp j else (0 : ℝ)) +
          ∑ j : Fin (n + 1), if j = i.succ then -x.ofLp j else (0 : ℝ)) := by
    have hpointwise :
        (fun j : Fin (n + 1) ↦
          (if j = i.castSucc then (1 : ℝ) else if j = i.succ then (-1 : ℝ) else 0) * x.ofLp j) =
        (fun j : Fin (n + 1) ↦
          (if j = i.castSucc then x.ofLp j else (0 : ℝ)) +
            (if j = i.succ then -x.ofLp j else (0 : ℝ))) := by
      ext j
      by_cases hleft : j = i.castSucc
      · -- At the left endpoint, the right-endpoint branch is impossible.
        simp [hleft, hcast_ne]
      · by_cases hright : j = i.succ
        · -- At the right endpoint, only the negative singleton contribution remains.
          simp [hright, hsucc_ne]
        · -- Every other column contributes zero to this row.
          simp [hleft, hright]
    rw [hpointwise, Finset.sum_add_distrib]
  rw [hsplit]
  -- Each singleton indicator sum evaluates at its distinguished adjacent endpoint.
  simp [sub_eq_add_neg]

/-- Evaluating the difference operator at `x` gives the adjacent difference `x_i - x_(i+1)` in coordinate `i`. -/
@[simp] theorem one_dimensional_total_variation_difference_operator_apply
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    one_dimensional_total_variation_difference_operator (n + 1) x i = x i.castSucc - x i.succ := by
  -- Rewrite the difference operator as the Euclidean linear map of the difference matrix.
  rw [one_dimensional_total_variation_difference_operator_eq]
  unfold Matrix.toEuclideanLin
  rw [Matrix.toLpLin_apply]
  -- Only the two adjacent entries in row `i` contribute to the matrix-vector product.
  simp only [PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    one_dimensional_total_variation_difference_matrix_apply]
  exact one_dimensional_total_variation_difference_row_sum x i

private theorem one_dimensional_total_variation_edge_bound_eq (e : Fin (n - 1)) :
    (n - 1) + 1 = n := by
  apply Nat.sub_add_cancel
  exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le e.pos (Nat.sub_le n 1))

/-- The left endpoint of the adjacent edge indexed by `e` for the one-dimensional TV difference
operator. -/
def one_dimensional_total_variation_edge_left (e : Fin (n - 1)) : Fin n :=
  e.castSucc.cast (by exact one_dimensional_total_variation_edge_bound_eq e)

/-- The right endpoint of the adjacent edge indexed by `e` for the one-dimensional TV difference
operator. -/
def one_dimensional_total_variation_edge_right (e : Fin (n - 1)) : Fin n :=
  e.succ.cast (by exact one_dimensional_total_variation_edge_bound_eq e)

/-- The left endpoint of edge `e` has index `e`. -/
@[simp] theorem one_dimensional_total_variation_edge_left_val (e : Fin (n - 1)) :
    (one_dimensional_total_variation_edge_left e).1 = e.1 :=
  rfl

/-- The right endpoint of edge `e` has index `e + 1`. -/
@[simp] theorem one_dimensional_total_variation_edge_right_val (e : Fin (n - 1)) :
    (one_dimensional_total_variation_edge_right e).1 = e.1 + 1 :=
  rfl

/-- Evaluating the difference operator on edge `e` is the difference between the values at the canonical adjacent
endpoints of `e`. -/
@[simp] theorem one_dimensional_total_variation_difference_operator_apply_edge
    (x : EuclideanSpace ℝ (Fin n)) (e : Fin (n - 1)) :
    one_dimensional_total_variation_difference_operator n x e = x (one_dimensional_total_variation_edge_left e) -
      x (one_dimensional_total_variation_edge_right e) := by
  cases n with
  | zero =>
      exact e.elim0
  | succ n =>
      simpa [one_dimensional_total_variation_edge_left,
        one_dimensional_total_variation_edge_right] using
        (one_dimensional_total_variation_difference_operator_apply (n := n) x e)

/-- The one-dimensional total-variation regularizer on `ℝ^n`, realized as the Euclidean `ℓ¹`
norm of the first-difference vector `one_dimensional_total_variation_difference_operator n x`. -/
def one_dimensional_total_variation (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  analysis_l1_penalty (one_dimensional_total_variation_difference_matrix n) x

/-- Expanding the one-dimensional total-variation regularizer gives the sum of adjacent absolute
differences. -/
theorem one_dimensional_total_variation_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation x =
      ∑ i : Fin n, |x i.castSucc - x i.succ| := by
  -- Expand the `ℓ¹` norm into the finite sum of coordinate absolute values.
  change EuclideanSpace.l1Norm
    (one_dimensional_total_variation_difference_operator (n + 1) x) = _
  rw [EuclideanSpace.l1Norm_eq_sum_abs]
  -- Each coordinate of `one_dimensional_total_variation_difference_operator (n + 1) x` is the adjacent difference from the previous theorem.
  congr with i
  rw [one_dimensional_total_variation_difference_operator_apply]

/-- For a datum and a positive real parameter, the total-variation denoising objective is
half the squared Euclidean residual norm plus the scaled sum of adjacent absolute differences. -/
abbrev one_dimensional_total_variation_denoising_objective
    (d : EuclideanSpace ℝ (Fin n)) (lam : Set.Ioi (0 : ℝ)) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  fun x ↦ ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
    (((lam : ℝ) * one_dimensional_total_variation x : ℝ) : EReal)

/-- Evaluating the one-dimensional total-variation denoising objective gives the quadratic
data-fidelity term plus the scaled total-variation penalty. -/
@[simp] theorem one_dimensional_total_variation_denoising_objective_apply
    (d x : EuclideanSpace ℝ (Fin n)) (lam : Set.Ioi (0 : ℝ)) :
    one_dimensional_total_variation_denoising_objective d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        (((lam : ℝ) * one_dimensional_total_variation x : ℝ) : EReal) := by
  rfl

end

section

variable {n : ℕ}

-- Proof sketch: if `i < n / 2`, then `2 i + 1 < n`, so `2 i < n - 1`; this is exactly the range
-- condition for an adjacent edge index of `one_dimensional_total_variation_difference_operator n`.
/-- The `i`-th even-starting adjacent edge determines a canonical edge index in `Fin (n - 1)`. -/
theorem one_dimensional_total_variation_even_edge_lt (i : Fin (n / 2)) :
    2 * i.1 < n - 1 := by
  -- Reduce the degenerate `n = 0` case to the empty index type, then finish the positive-length
  -- cases by Presburger arithmetic on `i.is_lt`.
  cases n with
  | zero =>
      exact i.elim0
  | succ n =>
      have hi : i.1 < (Nat.succ n) / 2 := i.is_lt
      omega

/-- The `i`-th even-starting adjacent edge, viewed as an edge of the canonical first-difference
operator. -/
def one_dimensional_total_variation_even_edge (i : Fin (n / 2)) : Fin (n - 1) :=
  ⟨2 * i.1, one_dimensional_total_variation_even_edge_lt i⟩

/-- The even edge index has underlying value `2 i`. -/
@[simp] theorem one_dimensional_total_variation_even_edge_val (i : Fin (n / 2)) :
    (one_dimensional_total_variation_even_edge i).1 = 2 * i.1 :=
  rfl

-- Proof sketch: if `i < (n - 1) / 2`, then `2 i + 2 < n`, so `2 i + 1 < n - 1`; this is the
-- odd-start edge index in the canonical adjacent-edge family.
/-- The `i`-th odd-starting adjacent edge determines a canonical edge index in `Fin (n - 1)`. -/
theorem one_dimensional_total_variation_odd_edge_lt (i : Fin ((n - 1) / 2)) :
    2 * i.1 + 1 < n - 1 := by
  -- Reduce the degenerate `n = 0` case to the empty index type, then rewrite `n - 1` in the
  -- successor case and close the arithmetic bound with `omega`.
  cases n with
  | zero =>
      exact i.elim0
  | succ n =>
      have hi : i.1 < n / 2 := i.is_lt
      omega

/-- The `i`-th odd-starting adjacent edge, viewed as an edge of the canonical first-difference
operator. -/
def one_dimensional_total_variation_odd_edge (i : Fin ((n - 1) / 2)) : Fin (n - 1) :=
  ⟨2 * i.1 + 1, one_dimensional_total_variation_odd_edge_lt i⟩

/-- The odd edge index has underlying value `2 i + 1`. -/
@[simp] theorem one_dimensional_total_variation_odd_edge_val (i : Fin ((n - 1) / 2)) :
    (one_dimensional_total_variation_odd_edge i).1 = 2 * i.1 + 1 :=
  rfl

/-- The first split total-variation block
`g₁(x) = λ ∑ |x_(2 i) - x_(2 i + 1)|`, for the positive weight `lam : PosReal`,
realized as the sum over the even-starting adjacent edges of the canonical difference operator
`one_dimensional_total_variation_difference_operator n`. -/
def one_dimensional_total_variation_even_edge_penalty (lam : PosReal) : EuclideanSpace ℝ (Fin n) → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin (n / 2),
          |one_dimensional_total_variation_difference_operator n x
            (one_dimensional_total_variation_even_edge i)| : ℝ) : EReal)

-- Proof sketch: unfold `one_dimensional_total_variation_even_edge_penalty`; the displayed
-- even-start pair sum
-- is its defining formula.
/-- Evaluating the even-edge split penalty gives the scaled sum over the even-starting adjacent
TV edges. -/
@[simp] theorem one_dimensional_total_variation_even_edge_penalty_apply (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    one_dimensional_total_variation_even_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin (n / 2),
            |one_dimensional_total_variation_difference_operator n x
              (one_dimensional_total_variation_even_edge i)| : ℝ) : EReal) :=
  rfl

/-- The second split total-variation block
`g₂(x) = λ ∑ |x_(2 i + 1) - x_(2 i + 2)|`, for the positive weight
`lam : PosReal`, realized as the sum over the odd-starting adjacent edges of the canonical
difference operator. -/
def one_dimensional_total_variation_odd_edge_penalty (lam : PosReal) : EuclideanSpace ℝ (Fin n) → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin ((n - 1) / 2),
          |one_dimensional_total_variation_difference_operator n x
            (one_dimensional_total_variation_odd_edge i)| : ℝ) : EReal)

-- Proof sketch: unfold `one_dimensional_total_variation_odd_edge_penalty`; the displayed odd-start
-- pair sum
-- is its defining formula.
/-- Evaluating the odd-edge split penalty gives the scaled sum over the odd-starting adjacent TV
edges. -/
@[simp] theorem one_dimensional_total_variation_odd_edge_penalty_apply (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    one_dimensional_total_variation_odd_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin ((n - 1) / 2),
            |one_dimensional_total_variation_difference_operator n x
              (one_dimensional_total_variation_odd_edge i)| : ℝ) : EReal) :=
  rfl

/-- The positive-weight odd-edge total-variation penalty equals the even-edge penalty
on the tail, since dropping the first coordinate shifts each odd-start edge to an even start. -/
theorem odd_edge_penalty_eq_even_edge_penalty_tail
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_penalty lam x =
      one_dimensional_total_variation_even_edge_penalty lam (WithLp.toLp 2 (Fin.tail x)) := by
  -- Expand both penalties and identify the same adjacent differences after the index shift.
  rw [one_dimensional_total_variation_odd_edge_penalty_apply,
    one_dimensional_total_variation_even_edge_penalty_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_dimensional_total_variation_difference_operator_apply_edge,
    one_dimensional_total_variation_difference_operator_apply_edge]
  have hleft :
      one_dimensional_total_variation_edge_left
          (one_dimensional_total_variation_odd_edge i) =
        (one_dimensional_total_variation_edge_left
          (one_dimensional_total_variation_even_edge i)).succ := by
    apply Fin.ext
    simp [one_dimensional_total_variation_odd_edge, one_dimensional_total_variation_even_edge]
  have hright :
      one_dimensional_total_variation_edge_right
          (one_dimensional_total_variation_odd_edge i) =
        (one_dimensional_total_variation_edge_right
          (one_dimensional_total_variation_even_edge i)).succ := by
    apply Fin.ext
    simp [one_dimensional_total_variation_odd_edge, one_dimensional_total_variation_even_edge]
  rw [hleft, hright]
  simp [Fin.tail]

/-- The left endpoint of the `i`-th even-starting edge is the coordinate `2 i`. -/
@[simp] theorem one_dimensional_total_variation_even_edge_left_val (i : Fin (n / 2)) :
    (one_dimensional_total_variation_edge_left (one_dimensional_total_variation_even_edge i)).1 =
      2 * i.1 := by
  simp [one_dimensional_total_variation_even_edge]

/-- The right endpoint of the `i`-th even-starting edge is the coordinate `2 i + 1`. -/
@[simp] theorem one_dimensional_total_variation_even_edge_right_val (i : Fin (n / 2)) :
    (one_dimensional_total_variation_edge_right (one_dimensional_total_variation_even_edge i)).1 =
      2 * i.1 + 1 := by
  simp [one_dimensional_total_variation_even_edge]

/-- The even-starting adjacent-edge index associated with a finite half-index. -/
theorem one_dimensional_total_variation_split_even_edge_lt
    (i : Fin ((n + 1) / 2)) : 2 * i.1 < n :=
  one_dimensional_total_variation_even_edge_lt (n := n + 1) i

/-- The explicit even-starting edge map into the `n` adjacent edges. -/
def one_dimensional_total_variation_split_even_edge
    (i : Fin ((n + 1) / 2)) : Fin n :=
  one_dimensional_total_variation_even_edge (n := n + 1) i

/-- The even edge map computes to twice its half-index. -/
@[simp] theorem one_dimensional_total_variation_split_even_edge_val
    (i : Fin ((n + 1) / 2)) :
    (one_dimensional_total_variation_split_even_edge i).1 = 2 * i.1 := rfl

/-- The odd-starting adjacent-edge index associated with a finite half-index. -/
theorem one_dimensional_total_variation_split_odd_edge_lt
    (i : Fin (n / 2)) : 2 * i.1 + 1 < n :=
  one_dimensional_total_variation_odd_edge_lt (n := n + 1) i

/-- The explicit odd-starting edge map into the `n` adjacent edges. -/
def one_dimensional_total_variation_split_odd_edge
    (i : Fin (n / 2)) : Fin n :=
  one_dimensional_total_variation_odd_edge (n := n + 1) i

/-- The odd edge map computes to twice its half-index plus one. -/
@[simp] theorem one_dimensional_total_variation_split_odd_edge_val
    (i : Fin (n / 2)) :
    (one_dimensional_total_variation_split_odd_edge i).1 = 2 * i.1 + 1 := rfl

/-- The EReal penalty formed by scaling the even-starting adjacent-edge absolute differences. -/
def one_dimensional_total_variation_split_even_edge_penalty
    (lam : PosReal) : EuclideanSpace ℝ (Fin (n + 1)) → EReal :=
  one_dimensional_total_variation_even_edge_penalty lam

/-- Evaluation of the even-edge penalty exposes its defining finite sum. -/
@[simp] theorem one_dimensional_total_variation_split_even_edge_penalty_apply
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_split_even_edge_penalty lam x =
      (((lam : ℝ) * ∑ i : Fin ((n + 1) / 2),
        |one_dimensional_total_variation_difference_operator (n + 1) x
          (one_dimensional_total_variation_split_even_edge i)| : ℝ) : EReal) := rfl

/-- The EReal penalty formed by scaling the odd-starting adjacent-edge absolute differences. -/
def one_dimensional_total_variation_split_odd_edge_penalty
    (lam : PosReal) : EuclideanSpace ℝ (Fin (n + 1)) → EReal :=
  one_dimensional_total_variation_odd_edge_penalty lam

/-- Evaluation of the odd-edge penalty exposes its defining finite sum. -/
@[simp] theorem one_dimensional_total_variation_split_odd_edge_penalty_apply
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_split_odd_edge_penalty lam x =
      (((lam : ℝ) * ∑ i : Fin (n / 2),
        |one_dimensional_total_variation_difference_operator (n + 1) x
          (one_dimensional_total_variation_split_odd_edge i)| : ℝ) : EReal) := rfl

/-- The finite sum of the two split penalties is their pointwise addition. -/
@[simp] theorem one_dimensional_total_variation_split_penalties_apply
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    finite_sum_objective (![one_dimensional_total_variation_split_even_edge_penalty lam,
      one_dimensional_total_variation_split_odd_edge_penalty lam] :
      Fin 2 → EuclideanSpace ℝ (Fin (n + 1)) → EReal) x =
      one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  rw [finite_sum_objective_apply, Fin.sum_univ_two]
  rfl

private def alternating_edge_index : Fin ((n + 1) / 2) ⊕ Fin (n / 2) → Fin n :=
  Sum.elim one_dimensional_total_variation_split_even_edge
    one_dimensional_total_variation_split_odd_edge

private theorem alternating_edge_index_bijective : Function.Bijective (@alternating_edge_index n) := by
  constructor
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hijVal : 2 * i.1 = 2 * j.1 := by
          simpa [alternating_edge_index] using congrArg Fin.val hab
        have hij : i = j := by
          apply Fin.ext
          omega
        simp [hij]
      | inr j =>
        have hijVal : 2 * i.1 = 2 * j.1 + 1 := by
          simpa [alternating_edge_index] using congrArg Fin.val hab
        omega
    | inr i =>
      cases b with
      | inl j =>
        have hijVal : 2 * i.1 + 1 = 2 * j.1 := by
          simpa [alternating_edge_index] using congrArg Fin.val hab
        omega
      | inr j =>
        have hijVal : 2 * i.1 + 1 = 2 * j.1 + 1 := by
          simpa [alternating_edge_index] using congrArg Fin.val hab
        have hij : i = j := by
          apply Fin.ext
          omega
        simp [hij]
  · intro e
    rcases Nat.even_or_odd e.1 with he | ho
    · rcases even_iff_exists_two_mul.mp he with ⟨k, hk⟩
      refine ⟨Sum.inl ⟨k, by omega⟩, ?_⟩
      apply Fin.ext
      simp [alternating_edge_index]
      omega
    · rcases odd_iff_exists_bit1.mp ho with ⟨k, hk⟩
      refine ⟨Sum.inr ⟨k, by omega⟩, ?_⟩
      apply Fin.ext
      simp [alternating_edge_index]
      omega

/-- The sum of absolute adjacent differences splits across even and odd starting edges. -/
theorem adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ e : Fin n, |one_dimensional_total_variation_difference_operator (n + 1) x e|) =
      (∑ i : Fin ((n + 1) / 2), |one_dimensional_total_variation_difference_operator (n + 1) x
        (one_dimensional_total_variation_split_even_edge i)|) +
      (∑ i : Fin (n / 2), |one_dimensional_total_variation_difference_operator (n + 1) x
        (one_dimensional_total_variation_split_odd_edge i)|) := by
  calc
    _ = ∑ s : Fin ((n + 1) / 2) ⊕ Fin (n / 2),
        |one_dimensional_total_variation_difference_operator (n + 1) x (alternating_edge_index s)| := by
      symm
      exact Fintype.sum_bijective (@alternating_edge_index n) (@alternating_edge_index_bijective n)
        (fun s ↦ |one_dimensional_total_variation_difference_operator (n + 1) x (alternating_edge_index s)|)
        (fun e ↦ |one_dimensional_total_variation_difference_operator (n + 1) x e|) (fun _ ↦ rfl)
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

namespace TotalVariation

/-- The total variation of a finite real Euclidean signal is the sum of the absolute
differences between adjacent coordinates. -/
theorem eq_sum_adjacent_abs_sub {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    one_dimensional_total_variation x =
      ∑ e : Fin (n - 1),
        |x (one_dimensional_total_variation_edge_right e) -
          x (one_dimensional_total_variation_edge_left e)| := by
  change EuclideanSpace.l1Norm (one_dimensional_total_variation_difference_operator n x) = _
  rw [EuclideanSpace.l1Norm_eq_sum_abs]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [one_dimensional_total_variation_difference_operator_apply_edge]
  exact abs_sub_comm _ _

/-- The one-dimensional total variation equals the sum over even and odd adjacent edges. -/
theorem eq_even_odd_edge_abs_sum (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation x =
      (∑ i : Fin ((n + 1) / 2), |one_dimensional_total_variation_difference_operator (n + 1) x
        (one_dimensional_total_variation_split_even_edge i)|) +
      (∑ i : Fin (n / 2), |one_dimensional_total_variation_difference_operator (n + 1) x
        (one_dimensional_total_variation_split_odd_edge i)|) := by
  change EuclideanSpace.l1Norm (one_dimensional_total_variation_difference_operator (n + 1) x) = _
  rw [EuclideanSpace.l1Norm_eq_sum_abs]
  exact adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum x

end TotalVariation

/-- The scaled one-dimensional total variation is the sum of the two split penalties. -/
theorem one_dimensional_total_variation_penalty_eq_split_penalties
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ↑((lam : ℝ) * one_dimensional_total_variation x) =
      one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  rw [one_dimensional_total_variation_split_even_edge_penalty_apply,
    one_dimensional_total_variation_split_odd_edge_penalty_apply, ← EReal.coe_add]
  congr 1
  rw [TotalVariation.eq_even_odd_edge_abs_sum, mul_add]

end
