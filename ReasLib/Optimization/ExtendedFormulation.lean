/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.Constraints.ExposedFace.Facet
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Facet certificates for linear extended formulations

A mixed linear system in original and auxiliary variables can be written
as an inequality system by stacking each equality with its negation.
For a set given by the projection of such a lift, every facet inequality
has an exact row-multiplier certificate. The inequality multipliers are
nonnegative and the equality multipliers are unrestricted. Their
combination cancels the auxiliary coefficients and recovers both the
facet coefficients and its right-hand side.
-/

public section

open scoped BigOperators Matrix

universe u v w

/-- The lifted feasible set of pairs satisfying the inequality block
`Aineq x + Bineq z ≤ bineq`. The variable index types are finite and the row index type is arbitrary. -/
@[expose] def linear_inequality_extended_system
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (Aineq : Matrix σ ι ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  {xz | Aineq.mulVec xz.1 + Bineq.mulVec xz.2 ≤ bineq}

/-- Membership in the inequality-only lift is the defining block inequality. -/
theorem mem_linear_inequality_extended_system_iff
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    {Aineq : Matrix σ ι ℝ} {Bineq : Matrix σ κ ℝ} {bineq : σ → ℝ}
    {xz : (ι → ℝ) × (κ → ℝ)} :
    xz ∈ linear_inequality_extended_system Aineq Bineq bineq ↔
      Aineq.mulVec xz.1 + Bineq.mulVec xz.2 ≤ bineq :=
  Iff.rfl

/-- Stacking the equality block with its negation turns
`linear_extended_system Aeq Beq beq Aineq Bineq bineq` into one pure inequality system on the
combined coordinates `Sum.elim x z`. -/
lemma mem_stacked_linear_extended_system_iff
    {n : ℕ}
    {ρ : Type u} {σ : Type v} {κ : Type w}
    [Fintype ρ] [Fintype σ] [Fintype κ]
    (Aeq : Matrix ρ (Fin n) ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ (Fin n) ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ)
    (x : Fin n → ℝ)
    (z : κ → ℝ) :
    Matrix.fromRows
        (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
        (-Matrix.fromCols Aeq Beq) *ᵥ
          Sum.elim x z ≤
      Sum.elim (Sum.elim bineq beq) (-beq) ↔
        (x, z) ∈ linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
  constructor
  · intro hx
    rw [mem_linear_extended_system_iff]
    constructor
    · apply le_antisymm
      · intro i
        -- The middle block recovers the forward equality inequality.
        have hi :
            (Matrix.fromRows
                (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
                (-Matrix.fromCols Aeq Beq) *ᵥ
                  Sum.elim x z) (Sum.inl (Sum.inr i)) ≤
              Sum.elim (Sum.elim bineq beq) (-beq) (Sum.inl (Sum.inr i)) :=
          hx (Sum.inl (Sum.inr i))
        simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
          Matrix.fromBlocks_mulVec, Pi.add_apply] using hi
      · intro i
        -- The bottom block supplies the reverse inequality after removing the minus signs.
        have hi :
            (Matrix.fromRows
                (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
                (-Matrix.fromCols Aeq Beq) *ᵥ
                  Sum.elim x z) (Sum.inr i) ≤
              Sum.elim (Sum.elim bineq beq) (-beq) (Sum.inr i) :=
          hx (Sum.inr i)
        have hi' : -((Aeq *ᵥ x + Beq *ᵥ z) i) ≤ (-beq) i := by
          simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
            Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.add_apply, add_comm] using hi
        simpa [add_comm] using (neg_le_neg_iff.mp hi')
    · intro i
      -- The top block is exactly the original inequality system.
      have hi :
          (Matrix.fromRows
              (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
              (-Matrix.fromCols Aeq Beq) *ᵥ
                Sum.elim x z) (Sum.inl (Sum.inl i)) ≤
            Sum.elim (Sum.elim bineq beq) (-beq) (Sum.inl (Sum.inl i)) :=
        hx (Sum.inl (Sum.inl i))
      simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
        Matrix.fromBlocks_mulVec, Pi.add_apply] using hi
  · intro hx
    rw [mem_linear_extended_system_iff] at hx
    intro s
    rcases s with (i | i) | i
    · -- The inequality block is supplied directly by the membership certificate.
      simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
        Matrix.fromBlocks_mulVec, Pi.add_apply] using hx.2 i
    · -- Equality constraints contribute the forward inequality on the middle block.
      have hi : (Aeq *ᵥ x + Beq *ᵥ z) i ≤ beq i := le_of_eq (congrFun hx.1 i)
      simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
        Matrix.fromBlocks_mulVec, Pi.add_apply] using hi
    · -- The reverse equality block is the negation of the same equality.
      have hi : -((Aeq *ᵥ x + Beq *ᵥ z) i) ≤ (-beq) i := by
        simp [congrFun hx.1 i]
      simpa [Matrix.fromRows_mulVec, Matrix.fromRows_fromCols_eq_fromBlocks,
        Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.add_apply, add_comm] using hi

/-- A nonnegative multiplier for the stacked pure-inequality encoding of
`Aineq x + Bineq z ≤ bineq`, `Aeq x + Beq z = beq` compresses to mixed multipliers on the original
inequality and equality blocks. -/
lemma exists_mixed_multiplier_of_stacked_multiplier
    {n : ℕ}
    {ρ : Type u} {σ : Type v} {κ : Type w}
    [Fintype ρ] [Fintype σ] [Fintype κ]
    (Aeq : Matrix ρ (Fin n) ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ (Fin n) ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ)
    (cₓ : Fin n → ℝ)
    (c_z : κ → ℝ)
    (δ : ℝ)
    (w : ((σ ⊕ ρ) ⊕ ρ) → ℝ)
    (hw_nonneg : 0 ≤ w)
    (hrow :
      w ᵥ*
        Matrix.fromRows
          (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
          (-Matrix.fromCols Aeq Beq) =
        Sum.elim cₓ c_z)
    (hδ :
      w ⬝ᵥ Sum.elim (Sum.elim bineq beq) (-beq) ≤ δ) :
    ∃ u : σ → ℝ, ∃ v : ρ → ℝ,
      0 ≤ u ∧
        u ᵥ* Aineq + v ᵥ* Aeq = cₓ ∧
          u ᵥ* Bineq + v ᵥ* Beq = c_z ∧
            u ⬝ᵥ bineq + v ⬝ᵥ beq ≤ δ := by
  let u : σ → ℝ := (w ∘ Sum.inl) ∘ Sum.inl
  let v₁ : ρ → ℝ := (w ∘ Sum.inl) ∘ Sum.inr
  let v₂ : ρ → ℝ := w ∘ Sum.inr
  let v : ρ → ℝ := v₁ - v₂
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · -- Only the original inequality block inherits the nonnegativity requirement.
    intro s
    exact hw_nonneg (Sum.inl (Sum.inl s))
  · -- Evaluate the stacked row equation on the `x` coordinates.
    ext j
    have hj :
        (u ᵥ* Aineq) j + (v₁ ᵥ* Aeq) j - (v₂ ᵥ* Aeq) j = cₓ j := by
      simpa [Function.comp, u, v₁, v₂, Matrix.vecMul_fromRows,
        Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg,
        Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        congrFun hrow (Sum.inl j)
    have hvj : (v ᵥ* Aeq) j = (v₁ ᵥ* Aeq) j - (v₂ ᵥ* Aeq) j := by
      simpa [v] using congrFun (Matrix.sub_vecMul Aeq v₁ v₂) j
    simpa [Pi.add_apply, hvj, sub_eq_add_neg, add_assoc] using hj
  · -- The same split on the `z` coordinates yields the second block equation.
    ext k
    have hk :
        (u ᵥ* Bineq) k + (v₁ ᵥ* Beq) k - (v₂ ᵥ* Beq) k = c_z k := by
      simpa [Function.comp, u, v₁, v₂, Matrix.vecMul_fromRows,
        Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg,
        Pi.add_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        congrFun hrow (Sum.inr k)
    have hvk : (v ᵥ* Beq) k = (v₁ ᵥ* Beq) k - (v₂ ᵥ* Beq) k := by
      simpa [v] using congrFun (Matrix.sub_vecMul Beq v₁ v₂) k
    simpa [Pi.add_apply, hvk, sub_eq_add_neg, add_assoc] using hk
  · -- The right-hand-side certificate splits across the three row blocks in the same way.
    have hw_split : w = Sum.elim (Sum.elim u v₁) v₂ := by
      funext r
      rcases r with (s | r) | r <;> rfl
    have hrhs :
        w ⬝ᵥ Sum.elim (Sum.elim bineq beq) (-beq) = u ⬝ᵥ bineq + v ⬝ᵥ beq := by
      calc
        w ⬝ᵥ Sum.elim (Sum.elim bineq beq) (-beq)
            = Sum.elim (Sum.elim u v₁) v₂ ⬝ᵥ Sum.elim (Sum.elim bineq beq) (-beq) := by
                rw [hw_split]
        _ = (Sum.elim u v₁) ⬝ᵥ Sum.elim bineq beq + v₂ ⬝ᵥ (-beq) := by
              rw [sumElim_dotProduct_sumElim]
        _ = (u ⬝ᵥ bineq + v₁ ⬝ᵥ beq) + v₂ ⬝ᵥ (-beq) := by
              rw [sumElim_dotProduct_sumElim]
        _ = u ⬝ᵥ bineq + v ⬝ᵥ beq := by
              simp [v, sub_eq_add_neg, add_assoc]
    rw [hrhs] at hδ
    exact hδ

/-- Every facet row of a set represented by a mixed linear lift admits an exact
certificate with a nonnegative inequality multiplier and an unrestricted equality multiplier.
The combined multipliers cancel the auxiliary coefficients and recover the facet bound. -/
lemma exists_exact_facet_multiplier_of_extended_formulation
    {m n : ℕ}
    {ρ : Type u} {σ : Type v} {κ : Type w}
    [Fintype ρ] [Fintype σ] [Fintype κ]
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (Aeq : Matrix ρ (Fin n) ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ (Fin n) ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ)
    (hfacets : ∀ i : Fin m, facet_defining_inequality P (A i) (b i))
    (hEF : P = Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq)
    (i : Fin m) :
    ∃ u : σ → ℝ, ∃ v : ρ → ℝ,
      0 ≤ u ∧
        u ᵥ* Aineq + v ᵥ* Aeq = A i ∧
          u ᵥ* Bineq + v ᵥ* Beq = 0 ∧
            u ⬝ᵥ bineq + v ⬝ᵥ beq = b i := by
  classical
  let M :
      Matrix ((σ ⊕ ρ) ⊕ ρ) (Fin n ⊕ κ) ℝ :=
    Matrix.fromRows
      (Matrix.fromRows (Matrix.fromCols Aineq Bineq) (Matrix.fromCols Aeq Beq))
      (-Matrix.fromCols Aeq Beq)
  let rhs : ((σ ⊕ ρ) ⊕ ρ) → ℝ := Sum.elim (Sum.elim bineq beq) (-beq)
  let c : Fin n ⊕ κ → ℝ := Sum.elim (A i) 0
  have hvalidFacet : is_valid_inequality P (A i) (b i) :=
    facet_defining_inequality_valid (hfacets i)
  rw [is_valid_inequality_iff] at hvalidFacet
  have hface_nonempty : (face_set P (A i) (b i)).Nonempty := by
    have hproper :
        is_proper_face P (face_set P (A i) (b i)) := by
      exact is_facet_to_is_proper_face (facet_defining_inequality_is_facet (hfacets i))
    exact (is_proper_face_iff.mp hproper).2.1
  rcases hface_nonempty with ⟨x₀, hx₀_face⟩
  have hx₀P : x₀ ∈ P := (mem_face_set_iff.mp hx₀_face).1
  have hx₀_eq : A i ⬝ᵥ x₀ = b i := (mem_face_set_iff.mp hx₀_face).2
  rw [hEF] at hx₀P
  rcases hx₀P with ⟨⟨xLift, z₀⟩, hz₀, hxLift⟩
  have hxLift_eq : xLift = x₀ := by simpa using hxLift
  subst xLift
  have hstack_nonempty : Set.Nonempty {y : Fin n ⊕ κ → ℝ | M *ᵥ y ≤ rhs} := by
    refine ⟨Sum.elim x₀ z₀, ?_⟩
    -- The lifted facet point is feasible for the stacked pure-inequality encoding.
    simpa [M, rhs] using
      (mem_stacked_linear_extended_system_iff Aeq Beq beq Aineq Bineq bineq x₀ z₀).2 hz₀
  have hvalid_stacked :
      is_valid_inequality {y : Fin n ⊕ κ → ℝ | M *ᵥ y ≤ rhs} c (b i) := by
    rw [is_valid_inequality_iff]
    intro y hy
    have hyEF :
        ((fun j ↦ y (Sum.inl j)), fun k ↦ y (Sum.inr k)) ∈
          linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
      have hySplit :
          Sum.elim (fun j ↦ y (Sum.inl j)) (fun k ↦ y (Sum.inr k)) = y := by
        funext s
        rcases s with j | k <;> rfl
      exact
        (mem_stacked_linear_extended_system_iff Aeq Beq beq Aineq Bineq bineq
          (fun j ↦ y (Sum.inl j)) (fun k ↦ y (Sum.inr k))).1 <| by
            simpa [M, rhs, hySplit] using hy
    have hyP : (fun j ↦ y (Sum.inl j)) ∈ P := by
      rw [hEF]
      exact ⟨((fun j ↦ y (Sum.inl j)), fun k ↦ y (Sum.inr k)), hyEF, rfl⟩
    have hyFacet := hvalidFacet hyP
    simpa [c, dotProduct, Finset.sum_sumElim] using hyFacet
  obtain ⟨w, hw_nonneg, hw_row, hw_rhs⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier M rhs c (b i) hstack_nonempty).mp
      hvalid_stacked
  obtain ⟨u, v, hu_nonneg, huA, huB, hu_rhs_le⟩ :=
    exists_mixed_multiplier_of_stacked_multiplier
      Aeq Beq beq Aineq Bineq bineq (A i) 0 (b i) w hw_nonneg hw_row hw_rhs
  have hz₀_eq := (mem_linear_extended_system_iff.mp hz₀).1
  have hz₀_le := (mem_linear_extended_system_iff.mp hz₀).2
  have hu_rhs_ge : b i ≤ u ⬝ᵥ bineq + v ⬝ᵥ beq := by
    -- Evaluate the mixed certificate at the lifted point where the facet inequality is tight.
    have hu_eval :
        u ⬝ᵥ (Aineq *ᵥ x₀ + Bineq *ᵥ z₀) =
          (u ᵥ* Aineq) ⬝ᵥ x₀ + (u ᵥ* Bineq) ⬝ᵥ z₀ := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hv_eval :
        v ⬝ᵥ (Aeq *ᵥ x₀ + Beq *ᵥ z₀) =
          (v ᵥ* Aeq) ⬝ᵥ x₀ + (v ᵥ* Beq) ⬝ᵥ z₀ := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hA_split :
        (u ᵥ* Aineq + v ᵥ* Aeq) ⬝ᵥ x₀ =
          (u ᵥ* Aineq) ⬝ᵥ x₀ + (v ᵥ* Aeq) ⬝ᵥ x₀ := by
      rw [add_dotProduct]
    have hB_split :
        (u ᵥ* Bineq + v ᵥ* Beq) ⬝ᵥ z₀ =
          (u ᵥ* Bineq) ⬝ᵥ z₀ + (v ᵥ* Beq) ⬝ᵥ z₀ := by
      rw [add_dotProduct]
    calc
      b i = (A i) ⬝ᵥ x₀ := hx₀_eq.symm
      _ = ((u ᵥ* Aineq + v ᵥ* Aeq) ⬝ᵥ x₀) + ((u ᵥ* Bineq + v ᵥ* Beq) ⬝ᵥ z₀) := by
            rw [huA, huB]
            simp
      _ = ((u ᵥ* Aineq) ⬝ᵥ x₀ + (v ᵥ* Aeq) ⬝ᵥ x₀) +
            ((u ᵥ* Bineq) ⬝ᵥ z₀ + (v ᵥ* Beq) ⬝ᵥ z₀) := by
            rw [hA_split, hB_split]
      _ = u ⬝ᵥ (Aineq *ᵥ x₀ + Bineq *ᵥ z₀) + v ⬝ᵥ (Aeq *ᵥ x₀ + Beq *ᵥ z₀) := by
            rw [hu_eval, hv_eval]
            ring
      _ ≤ u ⬝ᵥ bineq + v ⬝ᵥ beq := by
            gcongr
            exact dotProduct_le_dotProduct_of_nonneg_left hz₀_le hu_nonneg
            rw [hz₀_eq]
      _ = u ⬝ᵥ bineq + v ⬝ᵥ beq := rfl
  refine ⟨u, v, hu_nonneg, huA, huB, le_antisymm hu_rhs_le hu_rhs_ge⟩
