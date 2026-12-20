/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
public import ReasLib.Algebra.Group.BlockUpdate

/-!
# Coordinate sums and squared distances in finite ℓ² products

In a finite product of real inner product spaces, the adjoint of diagonal
duplication sums the coordinates. For a nonempty product, a tuple difference
splits orthogonally into a constant average correction and a zero-sum
remainder.

In real Euclidean coordinate space, squared distance splits into the
contributions of the leading coordinates and the squared distance between
the tails. The module also describes how a single block update changes
the sum of the blocks' dual representatives.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 12.
-/

@[expose] public section

open scoped BigOperators
open WithLp (toLp)

noncomputable section

universe u

section DuplicationAdjoint

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Proof sketch: use the defining adjoint identity
-- `⟪A z, y⟫ = ⟪z, A† y⟫`, expand the product inner product on `PiLp 2`, and rewrite the left-hand
-- side as `∑ i, ⟪z, y i⟫ = ⟪z, ∑ i, y i⟫`.
/-- In a complete real inner-product space, the Hilbert adjoint of the diagonal duplication
operator sends `y = (y₁, ..., y_p)` to the block sum `∑ i, y_i`. -/
@[simp]
theorem dual_block_duplication_adjoint_apply
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    (dual_block_duplication E p).adjoint y =
      ∑ i : Fin p, y i := by
  apply ext_inner_left ℝ
  intro z
  -- Move the adjoint across the inner product so only the duplication map acts on `z`.
  calc
    inner ℝ z ((dual_block_duplication E p).adjoint y) =
        inner ℝ (dual_block_duplication E p z) y := by
          simpa using
            (ContinuousLinearMap.adjoint_inner_right (dual_block_duplication E p) z y)
    _ = ∑ i : Fin p, inner ℝ z (y i) := by
          -- Expand the `PiLp` inner product and simplify each duplicated coordinate to `z`.
          simp [PiLp.inner_apply]
    _ = inner ℝ z (∑ i : Fin p, y i) := by
          -- Reassemble the coordinate sum as the inner product against the block sum.
          simpa using
            (inner_sum (s := Finset.univ) (f := fun i : Fin p ↦ y i) (x := z)).symm

end DuplicationAdjoint

section DuplicationLinearAdjoint

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner-product space, the adjoint of the linear map underlying
the diagonal duplication operator sends a tuple to its coordinate sum. -/
theorem dual_block_duplication_linear_adjoint_apply
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    ((dual_block_duplication E p).toLinearMap).adjoint y =
      ∑ i : Fin p, y i := by
  rw [LinearMap.adjoint_eq_toCLM_adjoint]
  change (dual_block_duplication E p).adjoint y = ∑ i : Fin p, y i
  exact dual_block_duplication_adjoint_apply y

end DuplicationLinearAdjoint

variable {ι : Type u} [Fintype ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constant tuples implement the adjoint of the coordinate-sum map on a finite real inner-product-space product. -/
lemma constant_tuple_inner_eq_sum_inner (x : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) (z : E) :
    inner ℝ (toLp 2 (fun _ : ι ↦ z)) x = inner ℝ z (∑ i, x i) := by
  -- Rewrite the `PiLp` inner product as a finite sum and collapse the repeated coordinate.
  rw [PiLp.inner_apply]
  simpa using (inner_sum (s := Finset.univ) (f := fun i : ι ↦ x i) (x := z)).symm

/-- The squared norm of a constant tuple in a finite real inner-product-space product is the cardinality times the squared norm of its value. -/
lemma constant_tuple_norm_sq (z : E) :
    ‖(toLp 2 (fun _ : ι ↦ z) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^ (2 : ℕ) = (Fintype.card ι : ℝ) * ‖z‖ ^ (2 : ℕ) := by
  -- The canonical `PiLp` `L²` formula turns the norm square into a repeated finite sum.
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- When the finite index type has positive cardinality, translating a tuple by the constant average correction gives coordinate sum `z`. -/
lemma sum_average_shift_eq (hcard : 0 < Fintype.card ι) (x : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) (z : E) :
    (∑ i,
      (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ j, x j)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) i) = z := by
  -- Summing the translated constant tuple recovers the prescribed codomain point.
  simp [Finset.sum_add_distrib, hcard.ne', smul_smul, add_assoc, add_comm, sub_eq_add_neg,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- For a nonempty finite family, the difference of two tuples splits orthogonally into its constant average correction and a zero-sum residual; their squared norms add. -/
lemma average_shift_norm_sq_split (hcard : 0 < Fintype.card ι) (x u : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) :
    let δ : E := (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))
    ‖u - x‖ ^ (2 : ℕ) =
      ‖toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) +
        ‖u - x - toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) := by
  let δ : E := (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))
  let c : PiLp (2 : ENNReal) (fun _ : ι ↦ E) := toLp 2 (fun _ : ι ↦ δ)
  let r : PiLp (2 : ENNReal) (fun _ : ι ↦ E) := u - x - c
  have hsum_zero : ∑ i, (r : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) i = 0 := by
    -- The residual lies in the kernel of the coordinate-sum map.
    calc
      ∑ i, (r : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) i = (∑ i, (u - x : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) i) - ∑ i, (c : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) i := by
            simp [r]
      _ = ((∑ i, u i) - (∑ i, x i)) - (Fintype.card ι : ℕ) • δ := by
            simp [c]
      _ = ((∑ i, u i) - (∑ i, x i)) - (Fintype.card ι : ℝ) • δ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ]
      _ = 0 := by
            simp [δ, smul_smul, hcard.ne']
  have horth : inner ℝ c r = 0 := by
    -- Orthogonality comes from pairing a constant tuple with a zero-sum residual.
    dsimp [c]
    rw [constant_tuple_inner_eq_sum_inner, hsum_zero]
    simp
  have hdecomp : u - x = c + r := by
    -- This is the defining decomposition of the affine fiber.
    ext i
    simp [c, r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Apply the real Pythagorean identity to the orthogonal decomposition.
  calc
    ‖u - x‖ ^ (2 : ℕ) = ‖c + r‖ ^ (2 : ℕ) := by
          rw [hdecomp]
    _ = ‖c‖ ^ (2 : ℕ) + 2 * inner ℝ c r + ‖r‖ ^ (2 : ℕ) := norm_add_sq_real _ _
    _ = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by
          simp [horth]
    _ = ‖toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) + ‖u - x - toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) := by
          simp [c, r]

section

variable {n : ℕ}

/-- Rebuild a vector in `ℝ^(n+2)` from its head pair and double
tail. -/
def prepend_pair (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  toLp 2 (Fin.cons (p 0) (Fin.cons (p 1) w))

/-- The rebuilt vector has head coordinate `p 0`. -/
@[simp] theorem prepend_pair_zero (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    prepend_pair p w 0 = p 0 := by
  -- Read the first coordinate from the `Fin.cons` reconstruction.
  simp [prepend_pair]

/-- The rebuilt vector has second coordinate `p 1`. -/
@[simp] theorem prepend_pair_one (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    prepend_pair p w 1 = p 1 := by
  -- Read the second coordinate from the same reconstruction.
  simp [prepend_pair]

/-- Dropping the first two coordinates of the rebuilt vector
recovers the tail block. -/
@[simp] theorem prepend_pair_double_tail (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    toLp 2 (Fin.tail (Fin.tail (prepend_pair p w))) = w := by
  -- After removing the head pair, only the tail block remains.
  ext i
  simp [prepend_pair, Fin.tail]

/-- Reading the first two coordinates of the rebuilt vector
recovers the input pair. -/
@[simp] theorem prepend_pair_head_pair (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    toLp 2 ![prepend_pair p w 0, prepend_pair p w 1] = p := by
  -- The head coordinates of `prepend_pair p w` were defined to be exactly `p`.
  ext i
  fin_cases i <;> simp [prepend_pair]

/-- Every vector in `ℝ^(n+2)` is recovered from its head pair and
double tail. -/
@[simp] theorem prepend_pair_reconstruct (x : EuclideanSpace ℝ (Fin (n + 2))) :
    prepend_pair (toLp 2 ![x 0, x 1]) (toLp 2 (Fin.tail (Fin.tail x))) = x := by
  -- Check the head coordinates and the tail coordinates separately.
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [prepend_pair]
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [prepend_pair]
    · intro j
      simp [prepend_pair, Fin.tail]

/-- The squared distance between two real Euclidean vectors on `Fin (n + 1)`
is the sum of the squared head-coordinate difference and the squared distance between their tails. -/
theorem EuclideanSpace.norm_sub_sq_eq_head_add_tail
    (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖u - x‖ ^ (2 : ℕ) =
      (u 0 - x 0) ^ (2 : ℕ) +
        ‖(toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))‖ ^ (2 : ℕ) := by
  -- Expand the squared norm as the sum of squared coordinates and separate the head term.
  have hfull := EuclideanSpace.real_norm_sq_eq (u - x)
  have htail := EuclideanSpace.real_norm_sq_eq ((toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x)))
  rw [Fin.sum_univ_succ] at hfull
  calc
    ‖u - x‖ ^ (2 : ℕ) = (u - x) 0 ^ (2 : ℕ) + ∑ i : Fin n, (u - x) i.succ ^ (2 : ℕ) := by
      simpa using hfull
    _ = (u 0 - x 0) ^ (2 : ℕ) +
          ∑ i : Fin n, ((toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))) i ^ (2 : ℕ) := by
      simp [Fin.tail, sub_eq_add_neg, pow_two, add_comm]
    _ = (u 0 - x 0) ^ (2 : ℕ) +
          ‖(toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))‖ ^ (2 : ℕ) := by
      rw [← htail]

/-- In `ℝ^(n+2)`, the squared Euclidean distance splits into the
two head-coordinate contributions and the squared norm of the double-tail difference. -/
theorem one_dimensional_total_variation_double_tail_norm_sq_split
    (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖u - x‖ ^ (2 : ℕ) =
      (u 0 - x 0) ^ (2 : ℕ) + (u 1 - x 1) ^ (2 : ℕ) +
        ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
  -- Expand the full norm and the tail norm, then identify the remaining sum with the double tail.
  have htail :
      ∑ i : Fin (n + 1), (u - x) i.succ ^ (2 : ℕ) =
        (u 1 - x 1) ^ (2 : ℕ) +
          ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
    have htail_sum :
        ∑ i : Fin (n + 1), (u - x) i.succ ^ (2 : ℕ) =
          ‖toLp 2 (Fin.tail u - Fin.tail x)‖ ^ (2 : ℕ) := by
      simpa [Fin.tail, sub_eq_add_neg, pow_two] using
        (EuclideanSpace.real_norm_sq_eq (toLp 2 (Fin.tail u - Fin.tail x))).symm
    have htail_full := EuclideanSpace.real_norm_sq_eq (toLp 2 (Fin.tail u - Fin.tail x))
    rw [Fin.sum_univ_succ] at htail_full
    have hdouble_sum :
        ∑ i : Fin n, (toLp 2 (Fin.tail u - Fin.tail x)) i.succ ^ (2 : ℕ) =
          ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
      simpa [Fin.tail, sub_eq_add_neg, pow_two] using
        (EuclideanSpace.real_norm_sq_eq
          ((toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x))))).symm
    calc
      ∑ i : Fin (n + 1), (u - x) i.succ ^ (2 : ℕ) =
          ‖toLp 2 (Fin.tail u - Fin.tail x)‖ ^ (2 : ℕ) := htail_sum
      _ = (u 1 - x 1) ^ (2 : ℕ) +
            ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
            rw [htail_full, hdouble_sum]
            simp [Fin.tail, sub_eq_add_neg, pow_two, add_comm]
  have hfull := EuclideanSpace.real_norm_sq_eq (u - x)
  rw [Fin.sum_univ_succ] at hfull
  calc
    ‖u - x‖ ^ (2 : ℕ) = (u - x) 0 ^ (2 : ℕ) + ∑ i : Fin (n + 1), (u - x) i.succ ^ (2 : ℕ) := by
      simpa using hfull
    _ = (u 0 - x 0) ^ (2 : ℕ) + (u 1 - x 1) ^ (2 : ℕ) +
          ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
      rw [htail]
      simp [sub_eq_add_neg, pow_two, add_assoc, add_comm]

end

/-- Updating one block by a displacement adds its dual representative to the sum of the dual
representatives of the blocks. -/
theorem sumDual_blockCoordinateUpdate
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → E) (i : ι) (d : E) :
    (∑ j, (InnerProductSpace.toDualMap ℝ E (block_coordinate_update w i d j) :
        Module.Dual ℝ E)) =
      (InnerProductSpace.toDualMap ℝ E d : Module.Dual ℝ E) +
        ∑ j, (InnerProductSpace.toDualMap ℝ E (w j) : Module.Dual ℝ E) := by
  ext z
  simp only [LinearMap.sum_apply, LinearMap.add_apply]
  change (∑ j, inner ℝ (block_coordinate_update w i d j) z) =
    inner ℝ d z + ∑ j, inner ℝ (w j) z
  rw [← sum_inner, ← sum_inner, sum_block_coordinate_update, inner_add_left, add_comm]
