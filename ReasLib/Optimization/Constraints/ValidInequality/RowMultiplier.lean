/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.Farkas
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Row multiplier certificates for valid inequalities

On a nonempty finite polyhedron `A *ᵥ x ≤ b`, a valid linear inequality has a
certificate consisting of nonnegative row weights that reproduce its normal and
give a weighted right-hand side no larger than its bound. The mixed version allows
unrestricted weights on equality rows by splitting each equality into two inequalities.
The module also gives the homogeneous specialization and an infeasible system
where validity holds vacuously and the certificate is absent.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Sections 3.8 and 3.18.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 22.
-/

open scoped BigOperators Matrix

public section

namespace is_valid_inequality

/-- On the nonempty solution set of a finite real system `A *ᵥ x ≤ b`, the inequality
`c ⬝ᵥ x ≤ δ` is valid if and only if there is a componentwise nonnegative row multiplier `u`
such that `u ᵥ* A = c` and `u ⬝ᵥ b ≤ δ`. -/
theorem iff_exists_nonneg_row_multiplier
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ)
    (b : m → ℝ)
    (c : n → ℝ)
    (δ : ℝ)
    (hP_nonempty : Set.Nonempty {x : n → ℝ | A *ᵥ x ≤ b}) :
    is_valid_inequality {x : n → ℝ | A *ᵥ x ≤ b} c δ ↔
      ∃ u : m → ℝ, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ δ := by
  rw [is_valid_inequality_iff]
  constructor
  · exact exists_nonneg_row_multiplier_of_valid_inequality A b c δ hP_nonempty
  · rintro ⟨u, hu_nonneg, hu_row, hub⟩ x hx
    calc
      c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by rw [hu_row]
      _ = u ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx hu_nonneg
      _ ≤ δ := hub

/-- A nonnegative combination of rows that reproduces the target normal and gives
a weighted bound at most the target bound certifies validity on the entire solution set. -/
theorem of_nonneg_row_combination
    {m n : Type*} [Fintype m] [Fintype n]
    (c : n → ℝ) (δ : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    {u : m → ℝ} (hu : 0 ≤ u) (hrow : (∑ i, u i • A i) = c)
    (hbound : (∑ i, u i * b i) ≤ δ) :
    is_valid_inequality {x : n → ℝ | A *ᵥ x ≤ b} c δ := by
  have hmul : u ᵥ* A = c := by
    ext j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hrow j
  rw [is_valid_inequality_iff]
  intro x hx
  calc
    c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by rw [hmul]
    _ = u ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
    _ ≤ u ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx hu
    _ ≤ δ := hbound

/-- On a nonempty finite solution set, validity is equivalent to a nonnegative combination
of the rows giving the target normal and a weighted bound at most the target bound. -/
theorem iff_exists_nonneg_row_combination
    {m n : Type*} [Fintype m] [Fintype n]
    (c : n → ℝ) (δ : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (hP : Set.Nonempty {x : n → ℝ | A *ᵥ x ≤ b}) :
    is_valid_inequality {x : n → ℝ | A *ᵥ x ≤ b} c δ ↔
      ∃ u : m → ℝ, 0 ≤ u ∧ (∑ i, u i • A i) = c ∧ (∑ i, u i * b i) ≤ δ := by
  constructor
  · intro h
    obtain ⟨u, hu, hrow, hbound⟩ := (iff_exists_nonneg_row_multiplier A b c δ hP).mp h
    refine ⟨u, hu, ?_, hbound⟩
    ext j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hrow j
  · rintro ⟨u, hu, hrow, hbound⟩
    exact of_nonneg_row_combination c δ A b hu hrow hbound

/-- A homogeneous inequality is valid on the homogeneous solution set exactly when its
normal is a nonnegative combination of the system's rows. -/
theorem iff_exists_nonneg_row_combination_zero
    {m n : Type*} [Fintype m] [Fintype n] (c : n → ℝ) (A : Matrix m n ℝ) :
    is_valid_inequality {x : n → ℝ | A *ᵥ x ≤ 0} c 0 ↔
      ∃ u : m → ℝ, 0 ≤ u ∧ (∑ i, u i • A i) = c := by
  have hP : Set.Nonempty {x : n → ℝ | A *ᵥ x ≤ 0} := ⟨0, by
    change A *ᵥ (0 : n → ℝ) ≤ 0
    simp⟩
  simpa using iff_exists_nonneg_row_combination c 0 A 0 hP

/-- The one-variable real system `0 *ᵥ x ≤ -1` has an empty feasible set, so
`x₀ ≤ 0` is vacuously valid. There is no nonnegative row multiplier with row
product equal to the coefficient vector of this inequality and right-hand-side
product at most zero. -/
theorem row_multiplier_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
    let c : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    is_valid_inequality {x : Fin 1 → ℝ | A *ᵥ x ≤ b} c 0 ∧
      ¬ Set.Nonempty {x : Fin 1 → ℝ | A *ᵥ x ≤ b} ∧
      ¬ ∃ u : Fin 1 → ℝ, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ 0 := by
  dsimp
  have h_empty :
      ¬ Set.Nonempty {x : Fin 1 → ℝ | (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x ≤ fun _ ↦ -1} := by
    rintro ⟨x, hx⟩
    change (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x ≤ fun _ ↦ -1 at hx
    have hx0 : (0 : ℝ) ≤ -1 := by
      simpa only [Matrix.zero_mulVec, Pi.zero_apply] using hx 0
    linarith
  refine ⟨is_valid_inequality_iff.mpr ?_, h_empty, ?_⟩
  · intro x hx
    exact False.elim (h_empty ⟨x, hx⟩)
  · rintro ⟨u, _, hu_row, _⟩
    have hcoord : (0 : ℝ) = 1 := by
      simpa only [Matrix.vecMul_zero, Pi.zero_apply] using congrFun hu_row 0
    linarith

end is_valid_inequality

section

variable {m p n : ℕ}

/-- The mixed system `A *ᵥ x ≤ b`, `C *ᵥ x = d` is equivalent to the stacked inequalities
`A *ᵥ x ≤ b`, `C *ᵥ x ≤ d`, and `-C *ᵥ x ≤ -d`. -/
private lemma stackedMixedConstraintSystem_feasible_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (x : Fin n → ℝ) :
    Matrix.fromRows (Matrix.fromRows A C) (-C) *ᵥ x ≤ Sum.elim (Sum.elim b d) (-d) ↔
      x ∈ mixed_constraint_polyhedron A b C d := by
  constructor
  · intro hx
    rw [mem_mixed_constraint_polyhedron]
    constructor
    · intro i
      -- The top block of the stacked system is exactly the original inequality subsystem.
      have hi :
          (Matrix.fromRows (Matrix.fromRows A C) (-C) *ᵥ x) (Sum.inl (Sum.inl i)) ≤
            Sum.elim (Sum.elim b d) (-d) (Sum.inl (Sum.inl i)) :=
        hx (Sum.inl (Sum.inl i))
      simpa [Matrix.fromRows_mulVec] using hi
    · apply le_antisymm
      · intro i
        -- The middle block recovers the forward inequality `C *ᵥ x ≤ d`.
        have hi :
            (Matrix.fromRows (Matrix.fromRows A C) (-C) *ᵥ x) (Sum.inl (Sum.inr i)) ≤
              Sum.elim (Sum.elim b d) (-d) (Sum.inl (Sum.inr i)) :=
          hx (Sum.inl (Sum.inr i))
        simpa [Matrix.fromRows_mulVec] using hi
      · intro i
        -- The bottom block yields the reverse inequality after removing the minus signs.
        have hi :
            (Matrix.fromRows (Matrix.fromRows A C) (-C) *ᵥ x) (Sum.inr i) ≤
              Sum.elim (Sum.elim b d) (-d) (Sum.inr i) :=
          hx (Sum.inr i)
        have hi' : -((C *ᵥ x) i) ≤ (-d) i := by
          simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec] using hi
        simpa using (neg_le_neg_iff.mp hi')
  · intro hx
    rw [mem_mixed_constraint_polyhedron] at hx
    intro s
    rcases s with (i | i) | i
    · -- The first block is supplied directly by the inequality membership certificate.
      simpa [Matrix.fromRows_mulVec] using hx.1 i
    · -- Equality constraints contribute the forward inequality on the second block.
      have hi : (C *ᵥ x) i ≤ d i := le_of_eq (congrFun hx.2 i)
      simpa [Matrix.fromRows_mulVec] using hi
    · -- Equality constraints also give the negated inequality on the third block.
      have hi : -((C *ᵥ x) i) ≤ (-d) i := by
        simp [congrFun hx.2 i]
      simpa [Matrix.fromRows_mulVec, Matrix.neg_mulVec] using hi

/-- A nonnegative row multiplier on the stacked inequality system with blocks `A`, `C`, and
`-C` yields a mixed certificate with nonnegative inequality multiplier `u` and unrestricted
equality multiplier `v`, given by the difference of the two equality-block multipliers. -/
private lemma exists_mixedRowMultiplier_of_stackedMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (w : ((Fin m ⊕ Fin p) ⊕ Fin p) → ℝ)
    (hw_nonneg : 0 ≤ w)
    (hrow : w ᵥ* Matrix.fromRows (Matrix.fromRows A C) (-C) = c)
    (hδ : w ⬝ᵥ Sum.elim (Sum.elim b d) (-d) ≤ δ) :
    ∃ u : Fin m → ℝ, ∃ v : Fin p → ℝ,
      0 ≤ u ∧ u ᵥ* A + v ᵥ* C = c ∧ u ⬝ᵥ b + v ⬝ᵥ d ≤ δ := by
  let u : Fin m → ℝ := (w ∘ Sum.inl) ∘ Sum.inl
  let v₁ : Fin p → ℝ := (w ∘ Sum.inl) ∘ Sum.inr
  let v₂ : Fin p → ℝ := w ∘ Sum.inr
  let v : Fin p → ℝ := v₁ - v₂
  refine ⟨u, v, ?_, ?_, ?_⟩
  · -- Only the original inequality block needs nonnegative multipliers.
    intro i
    exact hw_nonneg (Sum.inl (Sum.inl i))
  · -- Split the stacked row equation into the inequality and equality blocks.
    ext j
    have hj :
        (u ᵥ* A) j + (v₁ ᵥ* C) j - (v₂ ᵥ* C) j = c j := by
      simpa [Function.comp, u, v₁, v₂, Matrix.vecMul_fromRows, Matrix.vecMul_neg,
        Pi.add_apply, sub_eq_add_neg, add_assoc] using congrFun hrow j
    have hvCj : (v ᵥ* C) j = (v₁ ᵥ* C) j - (v₂ ᵥ* C) j := by
      simpa [v] using congrFun (Matrix.sub_vecMul C v₁ v₂) j
    have hEq : (u ᵥ* A) j + ((v₁ ᵥ* C) j - (v₂ ᵥ* C) j) = c j := by
      simpa [sub_eq_add_neg, add_assoc] using hj
    simpa [Pi.add_apply, hvCj] using hEq
  · -- The scalar certificate splits in the same way across the three row blocks.
    have hw_split :
        w = Sum.elim (Sum.elim u v₁) v₂ := by
      funext s
      rcases s with (i | i) | i <;> rfl
    have h_rhs :
        w ⬝ᵥ Sum.elim (Sum.elim b d) (-d) = u ⬝ᵥ b + v ⬝ᵥ d := by
      calc
        w ⬝ᵥ Sum.elim (Sum.elim b d) (-d)
            = Sum.elim (Sum.elim u v₁) v₂ ⬝ᵥ Sum.elim (Sum.elim b d) (-d) := by
                rw [hw_split]
        _ = (Sum.elim u v₁) ⬝ᵥ Sum.elim b d + v₂ ⬝ᵥ (-d) := by
              rw [sumElim_dotProduct_sumElim]
        _ = (u ⬝ᵥ b + v₁ ⬝ᵥ d) + v₂ ⬝ᵥ (-d) := by
              rw [sumElim_dotProduct_sumElim]
        _ = u ⬝ᵥ b + v ⬝ᵥ d := by
              simp [v, sub_eq_add_neg, add_assoc]
    rw [h_rhs] at hδ
    exact hδ

/-- If `u` is nonnegative, `u ᵥ* A + v ᵥ* C = c`, and `u ⬝ᵥ b + v ⬝ᵥ d ≤ δ`, then
`c ⬝ᵥ x ≤ δ` is valid on the mixed polyhedron. -/
private lemma isValidInequality_of_mixedRowMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (u : Fin m → ℝ)
    (v : Fin p → ℝ)
    (hu_nonneg : 0 ≤ u)
    (hrow : u ᵥ* A + v ᵥ* C = c)
    (hδ : u ⬝ᵥ b + v ⬝ᵥ d ≤ δ) :
    is_valid_inequality (mixed_constraint_polyhedron A b C d) c δ := by
  rw [is_valid_inequality_iff]
  intro x hx
  rw [mem_mixed_constraint_polyhedron] at hx
  -- Evaluate the row identity at `x`, then bound the inequality block by feasibility.
  calc
    c ⬝ᵥ x = (u ᵥ* A + v ᵥ* C) ⬝ᵥ x := by rw [← hrow]
    _ = (u ᵥ* A) ⬝ᵥ x + (v ᵥ* C) ⬝ᵥ x := by rw [add_dotProduct]
    _ = u ⬝ᵥ (A *ᵥ x) + v ⬝ᵥ (C *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (A *ᵥ x) + v ⬝ᵥ d := by rw [hx.2]
    _ ≤ u ⬝ᵥ b + v ⬝ᵥ d := by
          exact add_le_add (dotProduct_le_dotProduct_of_nonneg_left hx.1 hu_nonneg) le_rfl
    _ ≤ δ := hδ

/-- On the nonempty mixed polyhedron `{x | A *ᵥ x ≤ b, C *ᵥ x = d}`, the inequality
`c ⬝ᵥ x ≤ δ` is valid if and only if there are multipliers `u` and `v` with `0 ≤ u`,
`u ᵥ* A + v ᵥ* C = c`, and `u ⬝ᵥ b + v ⬝ᵥ d ≤ δ`. The equality multiplier `v` is
unrestricted. -/
theorem valid_inequality_iff_exists_mixed_row_multiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (hP_nonempty : (mixed_constraint_polyhedron A b C d).Nonempty) :
    is_valid_inequality (mixed_constraint_polyhedron A b C d) c δ ↔
      ∃ u : Fin m → ℝ, ∃ v : Fin p → ℝ,
        0 ≤ u ∧ u ᵥ* A + v ᵥ* C = c ∧ u ⬝ᵥ b + v ⬝ᵥ d ≤ δ := by
  constructor
  · intro hvalid
    let M : Matrix ((Fin m ⊕ Fin p) ⊕ Fin p) (Fin n) ℝ :=
      Matrix.fromRows (Matrix.fromRows A C) (-C)
    let r : ((Fin m ⊕ Fin p) ⊕ Fin p) → ℝ := Sum.elim (Sum.elim b d) (-d)
    have hM_nonempty : Set.Nonempty {x : Fin n → ℝ | M *ᵥ x ≤ r} := by
      rcases hP_nonempty with ⟨x₀, hx₀⟩
      refine ⟨x₀, ?_⟩
      -- Rewrite the mixed feasibility witness into the stacked inequality owner.
      simpa [M, r] using
        (stackedMixedConstraintSystem_feasible_iff A b C d x₀).mpr hx₀
    have hvalid_stacked :
        ∀ ⦃x : Fin n → ℝ⦄, x ∈ {x : Fin n → ℝ | M *ᵥ x ≤ r} → c ⬝ᵥ x ≤ δ := by
      intro x hx
      -- Every feasible point of the stacked system is feasible for the mixed owner.
      have hx_mixed : x ∈ mixed_constraint_polyhedron A b C d := by
        simpa [M, r] using (stackedMixedConstraintSystem_feasible_iff A b C d x).mp hx
      exact is_valid_inequality_iff.mp hvalid hx_mixed
    obtain ⟨w, hw_nonneg, hw_row, hw_δ⟩ :=
      exists_nonneg_row_multiplier_of_valid_inequality M r c δ hM_nonempty hvalid_stacked
    -- Compress the stacked nonnegative certificate to the mixed `(u, v)` certificate.
    exact exists_mixedRowMultiplier_of_stackedMultiplier A b C d c δ w hw_nonneg hw_row hw_δ
  · rintro ⟨u, v, hu_nonneg, hrow, hδ⟩
    -- Evaluate the mixed row certificate directly at each feasible point.
    exact isValidInequality_of_mixedRowMultiplier A b C d c δ u v hu_nonneg hrow hδ

/-- A valid inequality `c ⬝ᵥ x ≤ δ` on the nonempty system `A *ᵥ x ≤ b`, `C *ᵥ x = d`
extends to the system `A *ᵥ x ≤ b` after subtracting the equality contributions
`v ᵥ* C` from its coefficients and `v ⬝ᵥ d` from its bound for some multiplier `v`. -/
theorem is_valid_inequality.exists_sub_eq_row_multiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (hP_nonempty : (mixed_constraint_polyhedron A b C d).Nonempty)
    (hvalid : is_valid_inequality (mixed_constraint_polyhedron A b C d) c δ) :
    ∃ v : Fin p → ℝ, is_valid_inequality (primal_feasible_region A b)
      (c - v ᵥ* C) (δ - v ⬝ᵥ d) := by
  obtain ⟨u, v, hu_nonneg, hrow, hbound⟩ :=
    (valid_inequality_iff_exists_mixed_row_multiplier A b C d c δ hP_nonempty).mp hvalid
  refine ⟨v, is_valid_inequality_iff.mpr ?_⟩
  intro x hx
  have hresidual : c - v ᵥ* C = u ᵥ* A := (eq_sub_of_add_eq hrow).symm
  calc
    (c - v ᵥ* C) ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by rw [hresidual]
    _ = u ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
    _ ≤ u ⬝ᵥ b :=
      dotProduct_le_dotProduct_of_nonneg_left ((mem_primal_feasible_region_iff A b x).mp hx)
        hu_nonneg
    _ ≤ δ - v ⬝ᵥ d := le_sub_iff_add_le.mpr hbound

end
