/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Rearrangement
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Doubly stochastic matrices and rearrangement

Squaring the entries of a real orthogonal matrix gives a doubly
stochastic matrix. By the Birkhoff decomposition and the rearrangement
inequality, applying a doubly stochastic matrix to one of two
monovarying vectors cannot increase their dot product. Equality forces
each positively weighted permutation to preserve monovariation.

For ordered vectors, strict cuts preserve equality for the associated
prefix indicator and force zero entries on certain rectangles of the
Birkhoff matrix. Simultaneous reindexing of rows and columns carries the
decomposition to the corresponding orthostochastic matrix.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- Squaring the entries of an orthogonal matrix produces a doubly
stochastic matrix. -/
lemma orthogonal_entrywise_sq_mem_doubly_stochastic
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n) := by
  -- The row and column sums are the diagonal entries of `Q Qᵀ` and `Qᵀ Q`.
  exact (mem_doublyStochastic_iff_sum).2 <| by
    constructor
    · intro i j
      positivity
    constructor
    · intro i
      have hQQT : ((Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i = (1 : Matrix (Fin n) (Fin n) ℝ) i i := by
        simpa using congrFun
          (congrFun ((Matrix.mem_orthogonalGroup_iff (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2) i) i
      simpa [Matrix.mul_apply, pow_two] using hQQT
    · intro j
      have hQTQ : (((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ)) j j = (1 : Matrix (Fin n) (Fin n) ℝ) j j := by
        simpa using congrFun
          (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2) j) j
      simpa [Matrix.mul_apply, pow_two, mul_comm] using hQTQ

/-- The trace pairing of two diagonal matrices in relative orthogonal coordinates equals the dot
product against the entrywise square of the orthogonal matrix. -/
-- `orthogonal_trace_reduction` is already provided by the public import of
-- `OrthogonalGroup`; check this proof against the same statement as well.
example (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) =
      dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  calc
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ))
      = ∑ i, x i * ∑ j, (Q i j)^2 * y j := by
          rw [Matrix.trace]
          apply Finset.sum_congr rfl
          intro i hi
          change ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = _
          -- The left diagonal factor contributes the scalar `x i`.
          have hmul : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            rw [show (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i
                = ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) by rfl]
            rw [mul_assoc]
            simp [Matrix.diagonal, Matrix.mul_apply]
            ring_nf
            simpa [mul_assoc] using
              (Finset.mul_sum Finset.univ (fun j : Fin n => (Q i j)^2 * y j) (x i)).symm
          have hmul' : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            simpa [Matrix.diag] using hmul
          rw [hmul', diagonal_conj_entry y Q i]
    _ = dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
          simp [Matrix.mulVec, dotProduct]

/-- A doubly stochastic matrix does not increase the dot product of two
monovarying real vectors. -/
lemma doubly_stochastic_dotProduct_le_of_monovary (x y : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hxy : Monovary x y) (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    dotProduct x (P *ᵥ y) ≤ dotProduct x y := by
  obtain ⟨w, hw_nonneg, hw_sum, hwP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  calc
    dotProduct x (P *ᵥ y)
      = dotProduct x (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
          rw [hwP]
    _ = dotProduct x (∑ σ, w σ • ((σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)) := by
          rw [sum_mulVec]
          congr
          ext σ
          rw [smul_mulVec]
    _ = ∑ σ, dotProduct x (w σ • ((σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)) := by
          rw [dotProduct_sum]
    _ = ∑ σ, w σ * ∑ i, x i * y (σ i) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [dotProduct_smul]
          simp [Matrix.permMatrix_mulVec, dotProduct]
    _ ≤ ∑ σ, w σ * dotProduct x y := by
          apply Finset.sum_le_sum
          intro σ hσ
          exact mul_le_mul_of_nonneg_left (hxy.sum_mul_comp_perm_le_sum_mul) (hw_nonneg σ)
    _ = (∑ σ, w σ) * dotProduct x y := by
          simp [Finset.sum_mul]
    _ = dotProduct x y := by
          rw [hw_sum, one_mul]

/-- Equality in the Birkhoff expansion forces each permutation with
positive weight to be an equality case of the rearrangement inequality. -/
lemma fan_equality_implies_positive_weight_perm_monovary (x y : Fin n → ℝ)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (hxy : Monovary x y)
    (hEq : dotProduct x (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = dotProduct x y) :
    ∀ σ, 0 < w σ → Monovary x (y ∘ σ) := by
  intro σ hσ
  by_contra hσ_mono
  have hsum :
      dotProduct x (((∑ τ, w τ • τ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
        ∑ τ, w τ * ∑ i, x i * y (τ i) := by
    -- Expand the Birkhoff combination into the weighted sum of permutation pairings.
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [smul_mulVec, dotProduct_smul]
    simp [Matrix.permMatrix_mulVec, dotProduct]
  have hweighted :
      ∑ τ, w τ * ∑ i, x i * y (τ i) = ∑ τ, w τ * dotProduct x y := by
    -- Rewrite the equality hypothesis so both sides are expressed with the same convex weights.
    calc
      ∑ τ, w τ * ∑ i, x i * y (τ i)
        = dotProduct x (((∑ τ, w τ • τ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
            simp [hsum]
      _ = dotProduct x y := hEq
      _ = (∑ τ, w τ) * dotProduct x y := by rw [hw_sum, one_mul]
      _ = ∑ τ, w τ * dotProduct x y := by rw [Finset.sum_mul]
  have hle :
      ∀ τ, w τ * ∑ i, x i * y (τ i) ≤ w τ * dotProduct x y := by
    intro τ
    -- Each weighted permutation term is bounded by the rearrangement inequality.
    simpa [dotProduct] using
      mul_le_mul_of_nonneg_left (hxy.sum_mul_comp_perm_le_sum_mul (σ := τ)) (hw_nonneg τ)
  have hltσ_sum : ∑ i, x i * y (σ i) < dotProduct x y := by
    -- A positive-weight permutation that is not a monovary equality case would be strictly worse.
    simpa [dotProduct] using (hxy.sum_mul_comp_perm_lt_sum_mul_iff (σ := σ)).2 hσ_mono
  have hltσ :
      w σ * ∑ i, x i * y (σ i) < w σ * dotProduct x y := by
    exact mul_lt_mul_of_pos_left hltσ_sum hσ
  have hsum_lt :
      ∑ τ, w τ * ∑ i, x i * y (τ i) < ∑ τ, w τ * dotProduct x y := by
    -- One strict deficit at positive weight makes the whole convex combination strictly smaller.
    refine Finset.sum_lt_sum (fun τ hτ ↦ hle τ) ?_
    exact ⟨σ, Finset.mem_univ σ, hltσ⟩
  rw [hweighted] at hsum_lt
  exact (lt_irrefl _ hsum_lt).elim

/-- The Birkhoff convex combination preserves equality for every strict
binary prefix indicator coming from a strict spectral gap of `y`. -/
lemma strict_y_cut_prefix_indicator_equality
    {x y : Fin n → ℝ} (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ)
    (hw_sum : ∑ σ, w σ = 1) (hxy : Monovary x y)
    (hPermMonovary : ∀ σ, 0 < w σ → Monovary x (y ∘ σ))
    (hy : Antitone y) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    dotProduct x
        (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          (fun i => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  -- Expand the convex combination into weighted permutation pairings against the indicator.
  calc
    dotProduct x (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)
      = dotProduct x (∑ σ, w σ • ((σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) := by
          rw [sum_mulVec]
          congr
          ext σ
          rw [smul_mulVec]
    _ = ∑ σ, dotProduct x (w σ • ((σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) := by
          rw [dotProduct_sum]
    _ = ∑ σ, w σ * dotProduct x e := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [dotProduct_smul]
          by_cases hwσ : 0 < w σ
          · -- Positive weights inherit the strict-cut equality from the
            -- rearrangement equality case.
            have hEqσ :
                ∑ i, x i * (if σ i ≤ m then (1 : ℝ) else 0) = dotProduct x e := by
              simpa [e] using strict_y_cut_indicator_dotProduct_eq hy hxy
                (hPermMonovary σ hwσ) m hm hgap
            simpa [Matrix.permMatrix_mulVec, dotProduct, e] using congrArg (fun t => w σ * t) hEqσ
          · -- Zero weights contribute nothing to the convex sum.
            have hwσ0 : w σ = 0 := le_antisymm (le_of_not_gt hwσ) (hw_nonneg σ)
            simp [hwσ0]
    _ = (∑ σ, w σ) * dotProduct x e := by
          simp [Finset.sum_mul]
    _ = dotProduct x e := by
          rw [hw_sum, one_mul]

/-- A nonnegative combination of permutations that make two antitone sequences monovary
vanishes on the forbidden rectangles determined by their strict cuts. -/
lemma ordered_strict_cut_birkhoff_zero_pattern
    {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ π, 0 ≤ w π)
    (hPermMonovary : ∀ π, 0 < w π → Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
        (((∑ π, w π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
      (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
        (((∑ π, w π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)) := by
  constructor
  · intro hmr i j hi hj
    -- Each permutation term vanishes because a positive weight cannot send the lower row `i`
    -- into the `y`-prefix, and a zero weight contributes nothing.
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro π hπ
    by_cases hwπ : 0 < w π
    · have hno :
          ¬ π i ≤ m :=
        (ordered_positive_weight_perm_cut_support hx hy (hPermMonovary π hwπ)
          m hm hgap_y r hr hgap_x).1 hmr hi
      by_cases hEq : π i = j
      · exfalso
        exact hno (by simpa [hEq] using hj)
      · simp [Matrix.smul_apply, Equiv.Perm.permMatrix, hEq]
    · have hwπ0 : w π = 0 := le_antisymm (le_of_not_gt hwπ) (hw_nonneg π)
      simp [Matrix.smul_apply, hwπ0]
  · intro hrm i j hi hj
    -- The symmetric argument uses the upper-right forbidden rectangle from the split support
    -- statement.
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro π hπ
    by_cases hwπ : 0 < w π
    · have hno :
          ¬ m < π i :=
        (ordered_positive_weight_perm_cut_support hx hy (hPermMonovary π hwπ)
          m hm hgap_y r hr hgap_x).2 hrm hi
      by_cases hEq : π i = j
      · exfalso
        exact hno (by simpa [hEq] using hj)
      · simp [Matrix.smul_apply, Equiv.Perm.permMatrix, hEq]
    · have hwπ0 : w π = 0 := le_antisymm (le_of_not_gt hwπ) (hw_nonneg π)
      simp [Matrix.smul_apply, hwπ0]

/-- Simultaneously reindexing a permutation expansion and an orthostochastic matrix preserves
their equality when the weights are conjugated by the same permutation. -/
lemma ordered_birkhoff_matrix_eq_orthostochastic_conjugate
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hwP : ((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j : Fin n => (Q i j)^2) :
    let wOrd : Equiv.Perm (Fin n) → ℝ := fun π ↦ w (σ₀.symm.permCongr π)
    let QOrd : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ Q (σ₀.symm i) (σ₀.symm j)
    ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j)^2 := by
  dsimp
  ext i j
  -- Reindex the Birkhoff sum by conjugation so the ordered coordinates become explicit.
  calc
    ((∑ π, w (σ₀.symm.permCongr π) • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) i j)
      = ∑ π, w (σ₀.symm.permCongr π) * ((π.permMatrix ℝ) i j) := by
          simp [Matrix.sum_apply]
    _ = ∑ τ, w τ * (((σ₀.permCongr τ).permMatrix ℝ) i j) := by
          refine Fintype.sum_equiv σ₀.symm.permCongr
            (fun π : Equiv.Perm (Fin n) ↦
              w (σ₀.symm.permCongr π) * ((π.permMatrix ℝ) i j))
            (fun τ : Equiv.Perm (Fin n) ↦
              w τ * (((σ₀.permCongr τ).permMatrix ℝ) i j)) ?_
          intro π
          simp
    _ = ∑ τ, w τ * ((τ.permMatrix ℝ) (σ₀.symm i) (σ₀.symm j)) := by
          apply Finset.sum_congr rfl
          intro τ hτ
          have hentry :
              ((σ₀.permCongr τ) i = j) ↔ τ (σ₀.symm i) = σ₀.symm j := by
            constructor
            · intro hij
              apply σ₀.injective
              simpa using hij
            · intro hij
              simpa using congrArg σ₀ hij
          by_cases h : τ (σ₀.symm i) = σ₀.symm j
          · have hij : (σ₀.permCongr τ) i = j := hentry.mpr h
            simp [Equiv.Perm.permMatrix, h]
          · have hij : (σ₀.permCongr τ) i ≠ j := by
              intro hij
              exact h (hentry.mp hij)
            have hneq : σ₀ (τ (σ₀.symm i)) ≠ j := by
              intro hEq
              apply h
              apply σ₀.injective
              simpa using hEq
            simp [Equiv.Perm.permMatrix, h, hneq]
    _ = ((∑ τ, w τ • τ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) (σ₀.symm i) (σ₀.symm j)) := by
          simp [Matrix.sum_apply]
    _ = (Q (σ₀.symm i) (σ₀.symm j))^2 := by
          simpa using congrFun (congrFun hwP (σ₀.symm i)) (σ₀.symm j)

end

end
