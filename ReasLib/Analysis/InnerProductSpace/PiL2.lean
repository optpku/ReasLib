module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Ext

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
