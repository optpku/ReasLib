/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# One step of Fourier–Motzkin elimination

To eliminate the last variable from a finite system of weak linear inequalities,
the construction retains the rows with zero last coefficient and combines every
positive-coefficient row with every negative-coefficient row. Each pair expresses
that its lower bound on the last variable is at most its upper bound. The
resulting system characterizes exactly the vectors that extend to feasible
points of the original system.

The file counts the generated rows and constructs nonnegative multipliers that
recover each new row and right-hand side from the original system.
-/

open scoped BigOperators Matrix

@[expose] public section

variable {𝕜 : Type*}

section FourierStepData

variable [Ring 𝕜] [LinearOrder 𝕜]


/-- Rows with positive last coefficient in one Fourier-Motzkin step. -/
abbrev FourierPositiveIndex {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) :=
  { i : ι // 0 < A i (Fin.last n) }

/-- Rows with negative last coefficient in one Fourier-Motzkin step. -/
abbrev FourierNegativeIndex {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) :=
  { i : ι // A i (Fin.last n) < 0 }

/-- Rows whose last coefficient already vanishes. -/
abbrev FourierZeroIndex {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) :=
  { i : ι // A i (Fin.last n) = 0 }

/-- Indices for the inequalities produced by one Fourier-Motzkin step. -/
abbrev FourierStepIndex {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) :=
  (FourierPositiveIndex A × FourierNegativeIndex A) ⊕ FourierZeroIndex A

/-- The coefficient matrix of the one-step Fourier-Motzkin elimination system. -/
def fourier_step_matrix {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) :
    Matrix (FourierStepIndex A) (Fin n) 𝕜
  | Sum.inl ⟨i, k⟩, j =>
      A i.1 (Fin.last n) * A k.1 j.castSucc - A k.1 (Fin.last n) * A i.1 j.castSucc
  | Sum.inr i, j =>
      A i.1 j.castSucc

/-- The right-hand side of the one-step Fourier-Motzkin elimination system. -/
def fourier_step_rhs {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) :
    FourierStepIndex A → 𝕜
  | Sum.inl ⟨i, k⟩ =>
      A i.1 (Fin.last n) * b k.1 - A k.1 (Fin.last n) * b i.1
  | Sum.inr i =>
      b i.1

/-- One Fourier-Motzkin elimination step preserves a pointwise zero
right-hand side. -/
theorem FourierMotzkin.step_rhs_eq_zero_of_pointwise_zero
    {ι : Type*} {n : ℕ}
    (A : Matrix ι (Fin (n + 1)) 𝕜)
    {b : ι → 𝕜}
    (hb : ∀ i, b i = 0) :
    ∀ s : FourierStepIndex A, fourier_step_rhs A b s = 0 := by
  intro s
  -- Split the new inequality row according to the explicit Fourier-step rhs formula.
  rcases s with ⟨i, k⟩ | i
  · simp [fourier_step_rhs, hb i.1, hb k.1]
  · simp [fourier_step_rhs, hb i.1]

/-- The Fourier-Motzkin elimination system obtained from `A *ᵥ y ≤ b` by eliminating the last
coordinate, written canonically as the explicit eliminated matrix system. -/
abbrev satisfies_fourier_motzkin_step
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜) : Prop :=
  fourier_step_matrix A *ᵥ x ≤ fourier_step_rhs A b

/-- Expanded form of `satisfies_fourier_motzkin_step`. -/
theorem satisfies_fourier_motzkin_step_iff
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜) :
    satisfies_fourier_motzkin_step A b x ↔
      ((∀ i k : ι,
          0 < A i (Fin.last n) →
          A k (Fin.last n) < 0 →
            A i (Fin.last n) * (∑ j : Fin n, A k j.castSucc * x j) -
                A k (Fin.last n) * (∑ j : Fin n, A i j.castSucc * x j) ≤
              A i (Fin.last n) * b k - A k (Fin.last n) * b i) ∧
        ∀ i : ι,
          A i (Fin.last n) = 0 →
            (∑ j : Fin n, A i j.castSucc * x j) ≤ b i) := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i k hi_pos hk_neg
      have hpair :
          (fourier_step_matrix A *ᵥ x) (Sum.inl ⟨⟨i, hi_pos⟩, ⟨k, hk_neg⟩⟩) ≤
            fourier_step_rhs A b (Sum.inl ⟨⟨i, hi_pos⟩, ⟨k, hk_neg⟩⟩) := hx _
      have hpair' :
          ∑ j : Fin n,
              (A i (Fin.last n) * A k j.castSucc - A k (Fin.last n) * A i j.castSucc) * x j ≤
            A i (Fin.last n) * b k - A k (Fin.last n) * b i := by
        simpa [Matrix.mulVec, dotProduct, fourier_step_matrix, fourier_step_rhs] using hpair
      simpa [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, sub_eq_add_neg, left_distrib, right_distrib, mul_assoc]
        using hpair'
    · intro i hzero
      have hzero_row :
          (fourier_step_matrix A *ᵥ x) (Sum.inr ⟨i, hzero⟩) ≤
            fourier_step_rhs A b (Sum.inr ⟨i, hzero⟩) := hx _
      simpa [satisfies_fourier_motzkin_step, fourier_step_matrix, fourier_step_rhs,
        Matrix.mulVec, dotProduct] using hzero_row
  · rintro ⟨hpair, hzero⟩
    intro s
    rcases s with ⟨⟨i, hi_pos⟩, ⟨k, hk_neg⟩⟩ | ⟨i, hzero_row⟩
    · have hpair' :
          ∑ j : Fin n,
              (A i (Fin.last n) * A k j.castSucc - A k (Fin.last n) * A i j.castSucc) * x j ≤
            A i (Fin.last n) * b k - A k (Fin.last n) * b i := by
        simpa [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_sub_distrib, sub_eq_add_neg, left_distrib, right_distrib, mul_assoc]
          using hpair i k hi_pos hk_neg
      simpa [satisfies_fourier_motzkin_step, fourier_step_matrix, fourier_step_rhs,
        Matrix.mulVec, dotProduct] using hpair'
    · simpa [satisfies_fourier_motzkin_step, fourier_step_matrix, fourier_step_rhs,
        Matrix.mulVec, dotProduct] using hzero i hzero_row

end FourierStepData

section Ring

variable [Ring 𝕜]

/-- Decomposition of a row of `A *ᵥ (Fin.snoc x t)` as the contribution from the
first `n` coordinates plus the last-column term. -/
lemma mulVec_snoc_apply
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (x : Fin n → 𝕜) (t : 𝕜) (i : ι) :
    (A *ᵥ (Fin.snoc x t)) i =
      (∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * t := by
  -- Split the dot product into the first `n` coordinates and the last coordinate.
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

end Ring

section OrderedField

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A positive last coefficient rewrites a row inequality as an upper bound
for the last coordinate. -/
lemma positive_last_coordinate_row_iff
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜)
    {i : ι} {t : 𝕜} (hi_pos : 0 < A i (Fin.last n)) :
    (∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * t ≤ b i ↔
      t ≤ (b i - ∑ j : Fin n, A i j.castSucc * x j) / A i (Fin.last n) := by
  constructor
  · intro hrow
    -- Move the projected row sum to the right and divide by the positive coefficient.
    rw [le_div_iff₀ hi_pos]
    nlinarith [hrow]
  · intro ht
    -- Convert the bound on `t` back into the original row inequality.
    rw [le_div_iff₀ hi_pos] at ht
    nlinarith [ht]

/-- A negative last coefficient rewrites a row inequality as a lower bound
for the last coordinate. -/
lemma negative_last_coordinate_row_iff
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜)
    {i : ι} {t : 𝕜} (hi_neg : A i (Fin.last n) < 0) :
    (∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * t ≤ b i ↔
      ((∑ j : Fin n, A i j.castSucc * x j) - b i) / (-A i (Fin.last n)) ≤ t := by
  have hi_pos : 0 < -A i (Fin.last n) := by
    nlinarith [hi_neg]
  constructor
  · intro hrow
    -- Move the row inequality into lower-bound form and divide by the positive quantity `-aᵢₙ`.
    rw [div_le_iff₀ hi_pos]
    nlinarith [hrow]
  · intro ht
    -- Clear the denominator and recover the original row inequality.
    rw [div_le_iff₀ hi_pos] at ht
    nlinarith [ht]

/-- A feasible extension yields each paired Fourier-Motzkin inequality by
eliminating the last coordinate. -/
lemma pair_inequality_of_feasible_extension
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜) {t : 𝕜}
    (hxt : A *ᵥ (Fin.snoc x t) ≤ b) {i k : ι}
    (hi_pos : 0 < A i (Fin.last n)) (hk_neg : A k (Fin.last n) < 0) :
    A i (Fin.last n) * (∑ j : Fin n, A k j.castSucc * x j) -
        A k (Fin.last n) * (∑ j : Fin n, A i j.castSucc * x j) ≤
      A i (Fin.last n) * b k - A k (Fin.last n) * b i := by
  have hk_row :
      (∑ j : Fin n, A k j.castSucc * x j) + A k (Fin.last n) * t ≤ b k := by
    -- Rewrite the `k`th row into the textbook split form.
    simpa [mulVec_snoc_apply] using hxt k
  have hi_row :
      (∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * t ≤ b i := by
    -- Rewrite the `i`th row into the textbook split form.
    simpa [mulVec_snoc_apply] using hxt i
  have hk_scaled :
      A i (Fin.last n) *
          ((∑ j : Fin n, A k j.castSucc * x j) + A k (Fin.last n) * t) ≤
        A i (Fin.last n) * b k := by
    -- Multiply the `k`th inequality by the positive coefficient `aᵢₙ`.
    exact mul_le_mul_of_nonneg_left hk_row hi_pos.le
  have hi_scaled :
      (-A k (Fin.last n)) *
          ((∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * t) ≤
        (-A k (Fin.last n)) * b i := by
    -- Multiply the `i`th inequality by the positive coefficient `-aₖₙ`.
    exact mul_le_mul_of_nonneg_left hi_row (by nlinarith [hk_neg])
  -- Adding the scaled inequalities cancels the `t`-terms and produces the Fourier pair inequality.
  nlinarith [hk_scaled, hi_scaled]

/-- Each Fourier pair inequality says that every negative-row lower bound is
at most every positive-row upper bound. -/
lemma pair_inequality_yields_lower_le_upper
    {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜)
    {i k : ι} (hi_pos : 0 < A i (Fin.last n)) (hk_neg : A k (Fin.last n) < 0)
    (hpair :
      A i (Fin.last n) * (∑ j : Fin n, A k j.castSucc * x j) -
          A k (Fin.last n) * (∑ j : Fin n, A i j.castSucc * x j) ≤
        A i (Fin.last n) * b k - A k (Fin.last n) * b i) :
    ((∑ j : Fin n, A k j.castSucc * x j) - b k) / (-A k (Fin.last n)) ≤
      (b i - ∑ j : Fin n, A i j.castSucc * x j) / A i (Fin.last n) := by
  have hk_pos : 0 < -A k (Fin.last n) := by
    nlinarith [hk_neg]
  -- Clear the positive denominators and reduce to the given paired inequality.
  rw [div_le_div_iff₀ hk_pos hi_pos]
  nlinarith [hpair]

/-- A point satisfying the Fourier-Motzkin step admits a compatible choice
of the eliminated last coordinate. -/
lemma exists_feasible_last_coordinate_of_fourier_step
    {ι : Type*} [Finite ι] {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜) (x : Fin n → 𝕜)
    (hx : satisfies_fourier_motzkin_step A b x) :
    ∃ t : 𝕜, A *ᵥ (Fin.snoc x t) ≤ b := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hx' := (satisfies_fourier_motzkin_step_iff A b x).1 hx
  set posRows : Finset ι := Finset.univ.filter fun i ↦ 0 < A i (Fin.last n)
  set negRows : Finset ι := Finset.univ.filter fun i ↦ A i (Fin.last n) < 0
  set upper : ι → 𝕜 := fun i ↦
    (b i - ∑ j : Fin n, A i j.castSucc * x j) / A i (Fin.last n)
  set lower : ι → 𝕜 := fun i ↦
    ((∑ j : Fin n, A i j.castSucc * x j) - b i) / (-A i (Fin.last n))
  by_cases hneg : negRows.Nonempty
  · by_cases hpos : posRows.Nonempty
    · refine ⟨negRows.sup' hneg lower, ?_⟩
      intro i
      have hi_cases := lt_trichotomy (A i (Fin.last n)) 0
      rcases hi_cases with hi_neg | hzero | hi_pos
      · -- A negative row only requires the chosen `t` to lie above its lower bound.
        rw [mulVec_snoc_apply]
        have hi_mem : i ∈ negRows := by
          simp [negRows, hi_neg]
        have h_lower : lower i ≤ negRows.sup' hneg lower := by
          exact Finset.le_sup' lower hi_mem
        simpa [lower] using
          (negative_last_coordinate_row_iff A b x hi_neg).2 h_lower
      · -- A zero row is already part of the projected system.
        rw [mulVec_snoc_apply]
        have hzero_row : (∑ j : Fin n, A i j.castSucc * x j) ≤ b i := hx'.2 i hzero
        simpa [hzero] using hzero_row
      · -- A positive row follows because every lower bound is below its upper bound.
        rw [mulVec_snoc_apply]
        have hi_mem : i ∈ posRows := by
          simp [posRows, hi_pos]
        have h_upper : negRows.sup' hneg lower ≤ upper i := by
          refine Finset.sup'_le hneg lower ?_
          intro k hk
          have hk_neg : A k (Fin.last n) < 0 := by
            simpa [negRows] using hk
          exact
            pair_inequality_yields_lower_le_upper A b x hi_pos hk_neg
              (hx'.1 i k hi_pos hk_neg)
        simpa [upper] using
          (positive_last_coordinate_row_iff A b x hi_pos).2 h_upper
    · refine ⟨negRows.sup' hneg lower, ?_⟩
      intro i
      have hi_cases := lt_trichotomy (A i (Fin.last n)) 0
      rcases hi_cases with hi_neg | hzero | hi_pos
      · -- With no positive rows, negative rows are still handled by the supremum of lower bounds.
        rw [mulVec_snoc_apply]
        have hi_mem : i ∈ negRows := by
          simp [negRows, hi_neg]
        have h_lower : lower i ≤ negRows.sup' hneg lower := by
          exact Finset.le_sup' lower hi_mem
        simpa [lower] using
          (negative_last_coordinate_row_iff A b x hi_neg).2 h_lower
      · -- Zero rows remain unchanged after inserting the last coordinate.
        rw [mulVec_snoc_apply]
        have hzero_row : (∑ j : Fin n, A i j.castSucc * x j) ≤ b i := hx'.2 i hzero
        simpa [hzero] using hzero_row
      · -- Route correction: this branch is impossible because a positive coefficient would make
        -- `posRows` nonempty.
        exfalso
        apply hpos
        exact ⟨i, by simp [posRows, hi_pos]⟩
  · by_cases hpos : posRows.Nonempty
    · refine ⟨posRows.inf' hpos upper, ?_⟩
      intro i
      have hi_cases := lt_trichotomy (A i (Fin.last n)) 0
      rcases hi_cases with hi_neg | hzero | hi_pos
      · -- Route correction: this branch is impossible because a negative coefficient would make
        -- `negRows` nonempty.
        exfalso
        apply hneg
        exact ⟨i, by simp [negRows, hi_neg]⟩
      · -- Zero rows are already controlled by the second half of `hx`.
        rw [mulVec_snoc_apply]
        have hzero_row : (∑ j : Fin n, A i j.castSucc * x j) ≤ b i := hx'.2 i hzero
        simpa [hzero] using hzero_row
      · -- With no negative rows, the infimum of upper bounds is itself an admissible upper bound.
        rw [mulVec_snoc_apply]
        have hi_mem : i ∈ posRows := by
          simp [posRows, hi_pos]
        have h_upper : posRows.inf' hpos upper ≤ upper i := by
          exact Finset.inf'_le upper hi_mem
        simpa [upper] using
          (positive_last_coordinate_row_iff A b x hi_pos).2 h_upper
    · refine ⟨0, ?_⟩
      intro i
      have hi_cases := lt_trichotomy (A i (Fin.last n)) 0
      rcases hi_cases with hi_neg | hzero | hi_pos
      · -- Route correction: with both filtered sets empty, a negative row cannot occur.
        exfalso
        apply hneg
        exact ⟨i, by simp [negRows, hi_neg]⟩
      · -- Every surviving row has zero last coefficient, so `t = 0` is feasible.
        rw [mulVec_snoc_apply]
        have hzero_row : (∑ j : Fin n, A i j.castSucc * x j) ≤ b i := hx'.2 i hzero
        simpa [hzero] using hzero_row
      · -- Route correction: with both filtered sets empty, a positive row cannot occur.
        exfalso
        apply hpos
        exact ⟨i, by simp [posRows, hi_pos]⟩

/-- A vector of the first `n` coordinates satisfies the Fourier-Motzkin elimination
system if and only if it extends to a vector satisfying `A *ᵥ y ≤ b`. -/
theorem fourier_motzkin_step_iff_exists_last_coordinate
    {ι : Type*} [Finite ι] {n : ℕ} (A : Matrix ι (Fin (n + 1)) 𝕜) (b : ι → 𝕜)
    (x : Fin n → 𝕜) :
    satisfies_fourier_motzkin_step A b x ↔
      ∃ x_last : 𝕜, A *ᵥ (Fin.snoc x x_last) ≤ b := by
  constructor
  · -- The converse direction is the interval argument from the textbook proof.
    exact exists_feasible_last_coordinate_of_fourier_step A b x
  · rintro ⟨x_last, hx_last⟩
    exact (satisfies_fourier_motzkin_step_iff A b x).2 ⟨
      (fun i k hi_pos hk_neg ↦ pair_inequality_of_feasible_extension A b x hx_last hi_pos hk_neg),
      fun i hzero ↦ by
        -- When the last coefficient vanishes, the feasible row already equals the projected row.
        simpa [mulVec_snoc_apply, hzero] using hx_last i⟩

end OrderedField

section FourierRemarkInfrastructure

variable [Ring 𝕜] [LinearOrder 𝕜]

/-- The number of positive-negative row pairs is the product of the two row counts. -/
theorem fourier_pair_index_card {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    Fintype.card (FourierPositiveIndex A × FourierNegativeIndex A) =
      Fintype.card (FourierPositiveIndex A) * Fintype.card (FourierNegativeIndex A) := by
  simp

/-- The one-step Fourier-Motzkin index count is the pair count plus the zero-row count. -/
theorem fourier_step_index_card {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    Fintype.card (FourierStepIndex A) =
      Fintype.card (FourierPositiveIndex A) * Fintype.card (FourierNegativeIndex A) +
        Fintype.card (FourierZeroIndex A) := by
  simp

/-- The canonical nonnegative row multiplier associated to a one-step Fourier-Motzkin index. -/
def fourier_step_row_multiplier {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) : Fin m → 𝕜 :=
  match s with
  | Sum.inl ⟨i, k⟩ =>
      Pi.single i.1 (-A k.1 (Fin.last n)) + Pi.single k.1 (A i.1 (Fin.last n))
  | Sum.inr i =>
      Pi.single i.1 1

end FourierRemarkInfrastructure

section Ordered

variable {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Every component of the canonical Fourier-Motzkin row multiplier is nonnegative. -/
theorem fourier_step_row_multiplier_nonneg {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) :
    0 ≤ fourier_step_row_multiplier A s := by
  rcases s with ⟨i, k⟩ | i
  · have hik : i.1 ≠ k.1 := by
      intro h
      have hk : A i.1 (Fin.last n) < 0 := by simpa [h] using k.2
      exact lt_asymm hk i.2
    intro l
    by_cases hl : l = i.1
    · subst hl
      simp [fourier_step_row_multiplier, hik, le_of_lt (neg_pos.mpr k.2)]
    · by_cases hk : l = k.1
      · subst hk
        simp [fourier_step_row_multiplier, hl, i.2.le]
      · simp [fourier_step_row_multiplier, hl, hk]
  · intro l
    by_cases hl : l = i.1
    · subst hl
      simp [fourier_step_row_multiplier]
    · simp [fourier_step_row_multiplier, Pi.single, hl]

end Ordered

section Commutative

variable {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]

/-- The multiplier reconstructs the generated coefficient row and vanishes on the eliminated coordinate. -/
theorem fourier_step_row_multiplier_vecMul {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (s : FourierStepIndex A) :
    fourier_step_row_multiplier A s ᵥ* A =
      (Fin.lastCases (0 : 𝕜) (fourier_step_matrix A s) : Fin (n + 1) → 𝕜) := by
  rcases s with ⟨i, k⟩ | i
  · have hwA :
        fourier_step_row_multiplier A (Sum.inl (i, k)) ᵥ* A =
          (-A k.1 (Fin.last n)) • A.row i.1 + A i.1 (Fin.last n) • A.row k.1 := by
      simp [fourier_step_row_multiplier, Matrix.add_vecMul, Matrix.single_vecMul]
    ext j
    refine Fin.lastCases ?_ ?_ j
    · rw [hwA]
      simp [Matrix.row, mul_comm]
    · intro j'
      rw [hwA]
      simp [Matrix.row, fourier_step_matrix, Fin.lastCases_castSucc, sub_eq_add_neg, add_comm]
  · ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [fourier_step_row_multiplier, Fin.lastCases_last, i.2]
    · intro j'
      simp [fourier_step_row_multiplier, fourier_step_matrix, Fin.lastCases_castSucc]

/-- The multiplier dot-product with the original right-hand side is the generated step right-hand side. -/
theorem fourier_step_row_multiplier_dot_rhs {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (b : Fin m → 𝕜) (s : FourierStepIndex A) :
    fourier_step_row_multiplier A s ⬝ᵥ b = fourier_step_rhs A b s := by
  rcases s with ⟨i, k⟩ | i
  · calc
      fourier_step_row_multiplier A (Sum.inl (i, k)) ⬝ᵥ b =
          (Pi.single i.1 (-A k.1 (Fin.last n)) + Pi.single k.1 (A i.1 (Fin.last n))) ⬝ᵥ b := by
            rfl
      _ = Pi.single i.1 (-A k.1 (Fin.last n)) ⬝ᵥ b +
            Pi.single k.1 (A i.1 (Fin.last n)) ⬝ᵥ b := by
            rw [add_dotProduct]
      _ = (-A k.1 (Fin.last n)) * b i.1 + A i.1 (Fin.last n) * b k.1 := by
            rw [single_dotProduct, single_dotProduct]
      _ = fourier_step_rhs A b (Sum.inl (i, k)) := by
            simp [fourier_step_rhs, sub_eq_add_neg, add_comm]
  · simp [fourier_step_row_multiplier, fourier_step_rhs]

end Commutative


/-- A nonempty one-variable system of linear inequalities that is bounded
above has a greatest feasible value given by one positive-coefficient row. -/
lemma exists_isGreatest_one_variable_system_of_nonempty_bddAbove
    {ι : Type*} [Finite ι]
    (B : Matrix ι (Fin 1) ℝ)
    (r : ι → ℝ)
    (hnonempty : Set.Nonempty {z : ℝ | B *ᵥ (fun _ : Fin 1 ↦ z) ≤ r})
    (hbounded : BddAbove {z : ℝ | B *ᵥ (fun _ : Fin 1 ↦ z) ≤ r}) :
    ∃ h : ι, 0 < B h 0 ∧
      IsGreatest {z : ℝ | B *ᵥ (fun _ : Fin 1 ↦ z) ≤ r} (r h / B h 0) := by
  classical
  rcases hnonempty with ⟨z₀, hz₀⟩
  let posRows : Finset ι := (Set.toFinite {i : ι | 0 < B i 0}).toFinset
  have hrow_of_mem :
      ∀ {z : ℝ} (hz : B *ᵥ (fun _ : Fin 1 ↦ z) ≤ r) (i : ι), B i 0 * z ≤ r i := by
    intro z hz i
    simpa [Matrix.mulVec, dotProduct] using hz i
  have hpos_nonempty : posRows.Nonempty := by
    by_contra hpos_empty
    rcases hbounded with ⟨a, ha⟩
    have hcoeff_nonpos : ∀ i : ι, B i 0 ≤ 0 := by
      intro i
      by_contra hi
      exact hpos_empty ⟨i, by simp [posRows, not_le.mp hi]⟩
    let z' : ℝ := max a z₀ + 1
    have hz'_feasible : B *ᵥ (fun _ : Fin 1 ↦ z') ≤ r := by
      intro i
      have hz₀_row : B i 0 * z₀ ≤ r i := hrow_of_mem hz₀ i
      have hz'_ge : z₀ ≤ z' := by
        dsimp [z']
        linarith [le_max_right a z₀]
      have hmul : B i 0 * z' ≤ B i 0 * z₀ := by
        exact mul_le_mul_of_nonpos_left hz'_ge (hcoeff_nonpos i)
      simpa [Matrix.mulVec, dotProduct] using hmul.trans hz₀_row
    have hz'_gt : a < z' := by
      dsimp [z']
      linarith [le_max_left a z₀]
    exact (not_lt_of_ge (ha hz'_feasible)) hz'_gt
  rcases posRows.exists_min_image (fun i ↦ r i / B i 0) hpos_nonempty with
    ⟨h, hh_mem, hh_min⟩
  have hh_pos : 0 < B h 0 := by
    simpa [posRows] using hh_mem
  have hz₀_le : z₀ ≤ r h / B h 0 := by
    have hz₀_row : B h 0 * z₀ ≤ r h := hrow_of_mem hz₀ h
    exact (le_div_iff₀ hh_pos).2 (by simpa [mul_comm] using hz₀_row)
  refine ⟨h, hh_pos, ?_⟩
  constructor
  · -- The minimizing positive row gives a feasible terminal value.
    intro i
    by_cases hi_pos : 0 < B i 0
    · have hi_mem : i ∈ posRows := by
        simp [posRows, hi_pos]
      have hz_le : r h / B h 0 ≤ r i / B i 0 := hh_min i hi_mem
      simpa [Matrix.mulVec, dotProduct, mul_comm] using (le_div_iff₀ hi_pos).1 hz_le
    · have hi_nonpos : B i 0 ≤ 0 := le_of_not_gt hi_pos
      have hz₀_row : B i 0 * z₀ ≤ r i := hrow_of_mem hz₀ i
      have hmul : B i 0 * (r h / B h 0) ≤ B i 0 * z₀ := by
        exact mul_le_mul_of_nonpos_left hz₀_le hi_nonpos
      simpa [Matrix.mulVec, dotProduct] using hmul.trans hz₀_row
  · -- Any feasible value is bounded above by the positive row that realizes the minimum ratio.
    intro z hz
    have hz_row : B h 0 * z ≤ r h := hrow_of_mem hz h
    exact (le_div_iff₀ hh_pos).2 (by simpa [mul_comm] using hz_row)
