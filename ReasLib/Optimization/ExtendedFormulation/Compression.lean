/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming
import ReasLib.LinearAlgebra.Matrix.ConstraintSet
import ReasLib.LinearAlgebra.Matrix.Rank
import ReasLib.Set.FunctionLaws
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compression of nonnegative lifts

A feasible system `A x + F z = b` with `z ≥ 0` admits a mixed equality and
inequality formulation with the same projection onto the visible coordinates
`x`. Both the total number of rows and the total number of variables can be
bounded by the original combined dimension of `x` and `z`. The proof selects
independent equality rows and uses a basis of columns to express basic
coordinates in terms of the free coordinates.
-/

public section

open scoped BigOperators Matrix

namespace ExtendedFormulation

/-- An embedding of basis columns gives an ordering with the basis
columns first in their `Fin r` order, followed by the free visible and free auxiliary coordinates. -/
private theorem existsBasisOrderedColumnEquiv
    {n nr r : ℕ}
    (J : Fin r ↪ Fin n ⊕ Fin nr) :
    ∃ e :
        Fin n ⊕ Fin nr ≃
          Fin r ⊕
            ({j : Fin n // Sum.inl j ∉ Set.range J} ⊕
              {k : Fin nr // Sum.inr k ∉ Set.range J}),
      (∀ i : Fin r, e (J i) = Sum.inl i) ∧
        (∀ j : {j : Fin n // Sum.inl j ∉ Set.range J},
          e (Sum.inl j.1) = Sum.inr (Sum.inl j)) ∧
          (∀ k : {k : Fin nr // Sum.inr k ∉ Set.range J},
            e (Sum.inr k.1) = Sum.inr (Sum.inr k)) := by
  classical
  let freeEquiv :
      {c : Fin n ⊕ Fin nr // c ∉ Set.range J} ≃
        ({j : Fin n // Sum.inl j ∉ Set.range J} ⊕
          {k : Fin nr // Sum.inr k ∉ Set.range J}) :=
    { toFun := fun c =>
        match c with
        | ⟨Sum.inl j, hj⟩ => Sum.inl ⟨j, hj⟩
        | ⟨Sum.inr k, hk⟩ => Sum.inr ⟨k, hk⟩
      invFun := fun u =>
        match u with
        | Sum.inl j => ⟨Sum.inl j.1, j.2⟩
        | Sum.inr k => ⟨Sum.inr k.1, k.2⟩
      left_inv := by
        intro c
        cases c with
        | mk c hc =>
            cases c <;> rfl
      right_inv := by
        intro u
        cases u <;> rfl }
  let e :
      Fin n ⊕ Fin nr ≃
        Fin r ⊕
          ({j : Fin n // Sum.inl j ∉ Set.range J} ⊕
            {k : Fin nr // Sum.inr k ∉ Set.range J}) :=
    (Equiv.sumCompl fun c : Fin n ⊕ Fin nr ↦ c ∈ Set.range J).symm.trans
      (Equiv.sumCongr J.toEquivRange.symm freeEquiv)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    -- The chosen basis column `J i` lands in the leading `Fin r` block by construction.
    simp [e, freeEquiv]
  · intro j
    -- A visible coordinate outside the chosen basis lands in the free visible block.
    simp [e, freeEquiv, j.2]
  · intro k
    -- An auxiliary coordinate outside the chosen basis lands in the free auxiliary block.
    simp [e, freeEquiv, k.2]

/-- After reordering the stacked coordinates by a basis-first column
equivalence, the split basic/free coordinate vector is exactly the original stacked vector
precomposed with the inverse ordering. -/
private theorem basisOrderCoordinates_eq_split
    {n nr r : ℕ}
    (J : Fin r ↪ Fin n ⊕ Fin nr)
    (basisOrder :
      Fin n ⊕ Fin nr ≃
        Fin r ⊕
          ({j : Fin n // Sum.inl j ∉ Set.range J} ⊕
            {k : Fin nr // Sum.inr k ∉ Set.range J}))
    (hbasisOrder : ∀ i : Fin r, basisOrder (J i) = Sum.inl i)
    (hbasisOrderXFree :
      ∀ j : {j : Fin n // Sum.inl j ∉ Set.range J},
        basisOrder (Sum.inl j.1) = Sum.inr (Sum.inl j))
    (hbasisOrderZFree :
      ∀ k : {k : Fin nr // Sum.inr k ∉ Set.range J},
        basisOrder (Sum.inr k.1) = Sum.inr (Sum.inr k))
    (x : Fin n → ℝ)
    (z : Fin nr → ℝ) :
    Sum.elim
        (fun i : Fin r ↦ Sum.elim x z (J i))
        (Sum.elim
          (fun j : {j : Fin n // Sum.inl j ∉ Set.range J} ↦ x j.1)
          (fun k : {k : Fin nr // Sum.inr k ∉ Set.range J} ↦ z k.1)) =
      fun s ↦ Sum.elim x z (basisOrder.symm s) := by
  -- Evaluate the split coordinate vector on each branch of the basis-first sum type.
  ext s
  rcases s with i | s
  · simpa using
      congrArg (fun t : Fin n ⊕ Fin nr ↦ Sum.elim x z t)
        ((congrArg basisOrder.symm (hbasisOrder i)).symm).symm
  · rcases s with j | k
    · simpa using
        congrArg (fun t : Fin n ⊕ Fin nr ↦ Sum.elim x z t)
          ((congrArg basisOrder.symm (hbasisOrderXFree j)).symm).symm
    · simpa using
        congrArg (fun t : Fin n ⊕ Fin nr ↦ Sum.elim x z t)
          ((congrArg basisOrder.symm (hbasisOrderZFree k)).symm).symm

/-- The basis indices that point to visible coordinates inject into the
visible coordinate owner, so there are at most `n` such indices. -/
private theorem basicVisibleIndexCard_le
    {n nr r : ℕ}
    (J : Fin r ↪ Fin n ⊕ Fin nr) :
    Fintype.card {i : Fin r // ∃ j : Fin n, J i = Sum.inl j} ≤ n := by
  classical
  -- Send a visible basis index to the unique visible coordinate it selects.
  let visibleCoord : {i : Fin r // ∃ j : Fin n, J i = Sum.inl j} → Fin n :=
    fun i => Classical.choose i.2
  have hvisibleCoord_injective : Function.Injective visibleCoord := by
    intro i₁ i₂ hij
    apply Subtype.ext
    apply J.injective
    calc
      J i₁.1 = Sum.inl (visibleCoord i₁) := by
            exact Classical.choose_spec i₁.2
      _ = Sum.inl (visibleCoord i₂) := by
            rw [hij]
      _ = J i₂.1 := by
            exact (Classical.choose_spec i₂.2).symm
  simpa [visibleCoord] using Fintype.card_le_of_injective visibleCoord hvisibleCoord_injective

/-- The auxiliary coordinates split into chosen basis coordinates and free
coordinates, so their combined cardinality is exactly `nr`. -/
private theorem auxiliaryBasicAndFree_card_eq
    {n nr r : ℕ}
    (J : Fin r ↪ Fin n ⊕ Fin nr) :
    Fintype.card
        ({i : Fin r // ∃ k : Fin nr, J i = Sum.inr k} ⊕
          {k : Fin nr // Sum.inr k ∉ Set.range J}) = nr := by
  classical
  let auxBasic : Type :=
    {k : Fin nr // Sum.inr k ∈ Set.range J}
  let basicAuxEquiv :
      {i : Fin r // ∃ k : Fin nr, J i = Sum.inr k} ≃ auxBasic :=
    { toFun := fun i =>
        ⟨Classical.choose i.2, ⟨i.1, Classical.choose_spec i.2⟩⟩
      invFun := fun k =>
        ⟨Classical.choose k.2, ⟨k.1, Classical.choose_spec k.2⟩⟩
      left_inv := by
        intro i
        apply Subtype.ext
        have hk :
            Sum.inr (Classical.choose i.2) ∈ Set.range J := ⟨i.1, Classical.choose_spec i.2⟩
        exact J.injective ((Classical.choose_spec hk).trans (Classical.choose_spec i.2).symm)
      right_inv := by
        intro k
        apply Subtype.ext
        have hk :
            ∃ t : Fin nr, J (Classical.choose k.2) = Sum.inr t := ⟨k.1, Classical.choose_spec k.2⟩
        exact Sum.inr.inj ((Classical.choose_spec hk).symm.trans (Classical.choose_spec k.2)) }
  let p : Fin nr → Prop := fun k => Sum.inr k ∈ Set.range J
  calc
    Fintype.card
        ({i : Fin r // ∃ k : Fin nr, J i = Sum.inr k} ⊕
          {k : Fin nr // Sum.inr k ∉ Set.range J})
        = Fintype.card {i : Fin r // ∃ k : Fin nr, J i = Sum.inr k} +
            Fintype.card {k : Fin nr // Sum.inr k ∉ Set.range J} := by
            rw [Fintype.card_sum]
    _ = Fintype.card auxBasic + Fintype.card {k : Fin nr // Sum.inr k ∉ Set.range J} := by
          rw [Fintype.card_congr basicAuxEquiv]
    _ = nr := by
          simpa [auxBasic, p, Fintype.card_sum] using
            (Fintype.card_congr (Equiv.sumCompl p))

/-- Reindexing rows and visible/auxiliary coordinates along finite
equivalences commutes with matrix-vector multiplication. -/
private theorem reindexedMulVecApply
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α β ℝ)
    (eα : α ≃ γ)
    (eβ : β ≃ δ)
    (x : δ → ℝ) :
    Matrix.reindex eα eβ A *ᵥ x =
      fun i ↦ (A *ᵥ ((LinearEquiv.funCongrLeft ℝ ℝ eβ) x)) (eα.symm i) := by
  -- Evaluate the standard `mulVec` reindexing identity on the chosen vector.
  have hlin :=
    congrArg
      (fun T :
          (δ → ℝ) →ₗ[ℝ] γ → ℝ ↦
        T x)
      (Matrix.mulVecLin_reindex (R := ℝ) eα eβ A)
  ext i
  simpa [LinearMap.funLeft_apply] using congrFun hlin i

/-- Reindexing the visible coordinates of a linear extended formulation
to `Fin` preserves the projected set, while simultaneously reindexing the equality rows,
inequality rows, and auxiliary coordinates. -/
private theorem reindexVisibleCoordinates_image_linear_extended_formulation
    {n : ℕ}
    {α : Type*} [Fintype α]
    (eα : α ≃ Fin n)
    {κ ρ σ : Type*}
    [Fintype κ] [Fintype ρ] [Fintype σ]
    (Aeq : Matrix ρ α ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ α ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ) :
    ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm '' (
        Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq)) =
      Prod.fst ''
        linear_extended_system
          (Matrix.reindex (Fintype.equivFin ρ) eα Aeq)
          (Matrix.reindex (Fintype.equivFin ρ) (Fintype.equivFin κ) Beq)
          (fun i ↦ beq ((Fintype.equivFin ρ).symm i))
          (Matrix.reindex (Fintype.equivFin σ) eα Aineq)
          (Matrix.reindex (Fintype.equivFin σ) (Fintype.equivFin κ) Bineq)
          (fun i ↦ bineq ((Fintype.equivFin σ).symm i)) := by
  -- Transport witnesses through the visible-coordinate equivalence and the canonical `Fin`
  -- reindexings on the row and auxiliary owners.
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_image_fst_iff] at hy
    rcases hy with ⟨z, hz⟩
    rcases (mem_linear_extended_system_iff.mp hz) with ⟨hzEq, hzLe⟩
    let zFin := (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)).symm z
    have hyTransport :
        (LinearEquiv.funCongrLeft ℝ ℝ eα)
            ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y) = y := by
      simpa using (LinearEquiv.funCongrLeft ℝ ℝ eα).apply_symm_apply y
    have hzTransport :
        (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)) zFin = z := by
      simpa [zFin] using
        (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)).apply_symm_apply z
    have hAeq :
        Matrix.reindex (Fintype.equivFin ρ) eα Aeq *ᵥ
            ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y) =
          fun i ↦ (Aeq *ᵥ y) ((Fintype.equivFin ρ).symm i) := by
      calc
        Matrix.reindex (Fintype.equivFin ρ) eα Aeq *ᵥ
            ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y) =
          fun i ↦
            (Aeq *ᵥ
              ((LinearEquiv.funCongrLeft ℝ ℝ eα)
                ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y)))
              ((Fintype.equivFin ρ).symm i) := by
            exact reindexedMulVecApply Aeq (Fintype.equivFin ρ) eα
              ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y)
        _ = fun i ↦ (Aeq *ᵥ y) ((Fintype.equivFin ρ).symm i) := by
            rw [hyTransport]
    have hBeq :
        Matrix.reindex (Fintype.equivFin ρ) (Fintype.equivFin κ) Beq *ᵥ zFin =
          fun i ↦ (Beq *ᵥ z) ((Fintype.equivFin ρ).symm i) := by
      calc
        Matrix.reindex (Fintype.equivFin ρ) (Fintype.equivFin κ) Beq *ᵥ zFin =
          fun i ↦
            (Beq *ᵥ
              ((LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)) zFin))
              ((Fintype.equivFin ρ).symm i) := by
            exact reindexedMulVecApply Beq (Fintype.equivFin ρ) (Fintype.equivFin κ) zFin
        _ = fun i ↦ (Beq *ᵥ z) ((Fintype.equivFin ρ).symm i) := by
            rw [hzTransport]
    have hAineq :
        Matrix.reindex (Fintype.equivFin σ) eα Aineq *ᵥ
            ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y) =
          fun i ↦ (Aineq *ᵥ y) ((Fintype.equivFin σ).symm i) := by
      calc
        Matrix.reindex (Fintype.equivFin σ) eα Aineq *ᵥ
            ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y) =
          fun i ↦
            (Aineq *ᵥ
              ((LinearEquiv.funCongrLeft ℝ ℝ eα)
                ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y)))
              ((Fintype.equivFin σ).symm i) := by
            exact reindexedMulVecApply Aineq (Fintype.equivFin σ) eα
              ((LinearEquiv.funCongrLeft ℝ ℝ eα).symm y)
        _ = fun i ↦ (Aineq *ᵥ y) ((Fintype.equivFin σ).symm i) := by
            rw [hyTransport]
    have hBineq :
        Matrix.reindex (Fintype.equivFin σ) (Fintype.equivFin κ) Bineq *ᵥ zFin =
          fun i ↦ (Bineq *ᵥ z) ((Fintype.equivFin σ).symm i) := by
      calc
        Matrix.reindex (Fintype.equivFin σ) (Fintype.equivFin κ) Bineq *ᵥ zFin =
          fun i ↦
            (Bineq *ᵥ
              ((LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)) zFin))
              ((Fintype.equivFin σ).symm i) := by
            exact reindexedMulVecApply Bineq (Fintype.equivFin σ) (Fintype.equivFin κ) zFin
        _ = fun i ↦ (Bineq *ᵥ z) ((Fintype.equivFin σ).symm i) := by
            rw [hzTransport]
    rw [mem_image_fst_iff]
    refine ⟨zFin, ?_⟩
    refine mem_linear_extended_system_iff.mpr ?_
    constructor
    · -- The equality block is just the original one, read at the matching `Fin` row.
      ext i
      simp only [Pi.add_apply, hAeq, hBeq]
      exact congrFun hzEq ((Fintype.equivFin ρ).symm i)
    · -- The inequality block transports pointwise in exactly the same way.
      intro i
      simp only [Pi.add_apply, hAineq, hBineq]
      exact hzLe ((Fintype.equivFin σ).symm i)
  · intro hx
    rw [mem_image_fst_iff] at hx
    rcases hx with ⟨zFin, hz⟩
    rcases (mem_linear_extended_system_iff.mp hz) with ⟨hzEq, hzLe⟩
    let y := (LinearEquiv.funCongrLeft ℝ ℝ eα) x
    let z := (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin κ)) zFin
    have hyx :
        (LinearEquiv.funCongrLeft ℝ ℝ eα).symm y = x := by
      simpa [y] using
        (LinearEquiv.funCongrLeft ℝ ℝ eα).symm_apply_apply x
    have hAeq :
        ∀ i : ρ,
          (Aeq *ᵥ y) i =
            (Matrix.reindex (Fintype.equivFin ρ) eα Aeq *ᵥ x)
              ((Fintype.equivFin ρ) i) := by
      intro i
      have h :=
        congrFun
          (reindexedMulVecApply Aeq (Fintype.equivFin ρ) eα x)
          ((Fintype.equivFin ρ) i)
      simpa [y] using h.symm
    have hBeq :
        ∀ i : ρ,
          (Beq *ᵥ z) i =
            (Matrix.reindex (Fintype.equivFin ρ) (Fintype.equivFin κ) Beq *ᵥ zFin)
              ((Fintype.equivFin ρ) i) := by
      intro i
      have h :=
        congrFun
          (reindexedMulVecApply Beq (Fintype.equivFin ρ) (Fintype.equivFin κ) zFin)
          ((Fintype.equivFin ρ) i)
      simpa [z] using h.symm
    have hAineq :
        ∀ i : σ,
          (Aineq *ᵥ y) i =
            (Matrix.reindex (Fintype.equivFin σ) eα Aineq *ᵥ x)
              ((Fintype.equivFin σ) i) := by
      intro i
      have h :=
        congrFun
          (reindexedMulVecApply Aineq (Fintype.equivFin σ) eα x)
          ((Fintype.equivFin σ) i)
      simpa [y] using h.symm
    have hBineq :
        ∀ i : σ,
          (Bineq *ᵥ z) i =
            (Matrix.reindex (Fintype.equivFin σ) (Fintype.equivFin κ) Bineq *ᵥ zFin)
              ((Fintype.equivFin σ) i) := by
      intro i
      have h :=
        congrFun
          (reindexedMulVecApply Bineq (Fintype.equivFin σ) (Fintype.equivFin κ) zFin)
          ((Fintype.equivFin σ) i)
      simpa [z] using h.symm
    refine ⟨y, ?_, hyx⟩
    rw [mem_image_fst_iff]
    refine ⟨z, ?_⟩
    refine mem_linear_extended_system_iff.mpr ?_
    constructor
    · -- Evaluating the reindexed equality system at the original row indices recovers `hzEq`.
      ext i
      rw [Pi.add_apply, hAeq i, hBeq i]
      simpa using congrFun hzEq ((Fintype.equivFin ρ) i)
    · -- The transported inequalities specialize rowwise to the original formulation.
      intro i
      rw [Pi.add_apply, hAineq i, hBineq i]
      simpa using hzLe ((Fintype.equivFin σ) i)

end ExtendedFormulation

open ExtendedFormulation in
/-- A feasible lift of the form `A x + F z = b`, `z ≥ 0` with `n` visible and
`nr` auxiliary coordinates has a mixed equality and inequality formulation with the same visible
projection, at most `n + nr` total rows, and at most `n + nr` total variables. -/
lemma exists_compressed_nonnegative_lift
    {m n nr : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin nr) ℝ)
    (b : Fin m → ℝ)
    (hraw_nonempty :
      Set.Nonempty
        (Prod.fst '' linear_extended_system A F b
          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0)) :
    ∃ r s k : ℕ,
      ∃ hconstraints : r + s ≤ n + nr,
        ∃ hvariables : n + k ≤ n + nr,
          ∃ Aeq : Matrix (Fin r) (Fin n) ℝ,
            ∃ Beq : Matrix (Fin r) (Fin k) ℝ,
              ∃ beq : Fin r → ℝ,
                ∃ Aineq : Matrix (Fin s) (Fin n) ℝ,
                  ∃ Bineq : Matrix (Fin s) (Fin k) ℝ,
                    ∃ bineq : Fin s → ℝ,
                      Prod.fst '' linear_extended_system A F b
                          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 =
                        Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
  rcases hraw_nonempty with ⟨x₀, ⟨⟨x₀', z₀⟩, hz₀, hx₀⟩⟩
  have hx₀' : x₀' = x₀ := by simpa using hx₀
  subst x₀'
  let y₀ : Fin n ⊕ Fin nr → ℝ := Sum.elim x₀ z₀
  let M : Matrix (Fin m) (Fin n ⊕ Fin nr) ℝ := Matrix.fromCols A F
  have hy₀ : M *ᵥ y₀ = b := by
    -- Read the raw lift equality block as one equation system on the stacked coordinates.
    simpa [M, y₀, Matrix.fromCols_mulVec_sumElim] using
      (mem_linear_extended_system_iff.mp hz₀).1
  obtain ⟨r₀, hr₀_le, N₀, e₀, hN₀_linear, hEqSet⟩ :=
    Matrix.existsAffineEqualitySubsystem_le_ambient M b y₀ hy₀
  obtain ⟨basicCols₀, hbasicCols₀_unit⟩ := Matrix.exists_isUnit_column_submatrix_of_row_independent N₀ hN₀_linear
  let Aeq₀ : Matrix (Fin r₀) (Fin n) ℝ := fun i j ↦ N₀ i (Sum.inl j)
  let Beq₀ : Matrix (Fin r₀) (Fin nr) ℝ := fun i k ↦ N₀ i (Sum.inr k)
  have hsplitN₀ : Matrix.fromCols Aeq₀ Beq₀ = N₀ := by
    ext i j
    rcases j with j | k <;> rfl
  have hproj₀ :
      Prod.fst '' linear_extended_system A F b
          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 =
        Prod.fst '' linear_extended_system Aeq₀ Beq₀ e₀
          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 := by
    ext x
    constructor
    · rintro ⟨⟨x, z⟩, hxz, rfl⟩
      refine ⟨(x, z), ?_, rfl⟩
      rw [mem_linear_extended_system_iff] at hxz ⊢
      constructor
      · have hxM : M *ᵥ Sum.elim x z = b := by
          simpa [M, Matrix.fromCols_mulVec_sumElim] using hxz.1
        have hxN : N₀ *ᵥ Sum.elim x z = e₀ := by
          have hxMem :
              Sum.elim x z ∈ ({y : Fin n ⊕ Fin nr → ℝ | M *ᵥ y = b} : Set (Fin n ⊕ Fin nr → ℝ)) :=
            hxM
          rw [hEqSet] at hxMem
          exact hxMem
        simpa [← hsplitN₀, Matrix.fromCols_mulVec_sumElim] using hxN
      · exact hxz.2
    · rintro ⟨⟨x, z⟩, hxz, rfl⟩
      refine ⟨(x, z), ?_, rfl⟩
      rw [mem_linear_extended_system_iff] at hxz ⊢
      constructor
      · have hxN : N₀ *ᵥ Sum.elim x z = e₀ := by
          simpa [← hsplitN₀, Matrix.fromCols_mulVec_sumElim] using hxz.1
        have hxM : M *ᵥ Sum.elim x z = b := by
          have hxMem :
              Sum.elim x z ∈ ({y : Fin n ⊕ Fin nr → ℝ | N₀ *ᵥ y = e₀} : Set (Fin n ⊕ Fin nr → ℝ)) :=
            hxN
          rw [← hEqSet] at hxMem
          exact hxMem
        simpa [M, Matrix.fromCols_mulVec_sumElim] using hxM
      · exact hxz.2
  classical
  let B : Matrix (Fin r₀) (Fin r₀) ℝ := N₀.submatrix id basicCols₀
  let basicXIdx : Type := {i : Fin r₀ // ∃ j : Fin n, basicCols₀ i = Sum.inl j}
  let basicZIdx : Type := {i : Fin r₀ // ∃ k : Fin nr, basicCols₀ i = Sum.inr k}
  let xFree : Type := {j : Fin n // Sum.inl j ∉ Set.range basicCols₀}
  let zFree : Type := {k : Fin nr // Sum.inr k ∉ Set.range basicCols₀}
  let basicXCoord : basicXIdx → Fin n := fun i ↦ Classical.choose i.2
  let basicZCoord : basicZIdx → Fin nr := fun i ↦ Classical.choose i.2
  have hbasicXCoord :
      ∀ i : basicXIdx, basicCols₀ i.1 = Sum.inl (basicXCoord i) := by
    intro i
    exact Classical.choose_spec i.2
  have hbasicZCoord :
      ∀ i : basicZIdx, basicCols₀ i.1 = Sum.inr (basicZCoord i) := by
    intro i
    exact Classical.choose_spec i.2
  obtain ⟨basisOrder, hbasisOrder, hbasisOrderXFree, hbasisOrderZFree⟩ :=
    existsBasisOrderedColumnEquiv basicCols₀
  have hbasisOrder_symm :
      ∀ i : Fin r₀, basisOrder.symm (Sum.inl i) = basicCols₀ i := by
    intro i
    simpa using (congrArg basisOrder.symm (hbasisOrder i)).symm
  have hbasisOrderXFree_symm :
      ∀ j : xFree, basisOrder.symm (Sum.inr (Sum.inl j)) = Sum.inl j.1 := by
    intro j
    simpa using (congrArg basisOrder.symm (hbasisOrderXFree j)).symm
  have hbasisOrderZFree_symm :
      ∀ k : zFree, basisOrder.symm (Sum.inr (Sum.inr k)) = Sum.inr k.1 := by
    intro k
    simpa using (congrArg basisOrder.symm (hbasisOrderZFree k)).symm
  let N₁ : Matrix (Fin r₀) (Fin r₀ ⊕ (xFree ⊕ zFree)) ℝ :=
    Matrix.reindex (Equiv.refl _) basisOrder N₀
  let C : Matrix (Fin r₀) (xFree ⊕ zFree) ℝ := fun i j ↦ N₁ i (Sum.inr j)
  have hN₁_split : Matrix.fromCols B C = N₁ := by
    ext i j
    rcases j with j | j
    · change N₀ i (basicCols₀ j) = N₀ i (basisOrder.symm (Sum.inl j))
      rw [hbasisOrder_symm]
    · rfl
  let rhs : Fin r₀ → ℝ := B⁻¹ *ᵥ e₀
  let D : Matrix (Fin r₀) (xFree ⊕ zFree) ℝ := B⁻¹ * C
  let Dx : Matrix (Fin r₀) xFree ℝ := fun i j ↦ D i (Sum.inl j)
  let Dz : Matrix (Fin r₀) zFree ℝ := fun i k ↦ D i (Sum.inr k)
  have hD_split : Matrix.fromCols Dx Dz = D := by
    ext i j
    rcases j with j | k <;> rfl
  let visibleBasicMatrix : Matrix basicXIdx (Fin n) ℝ :=
    fun i j ↦ if j = basicXCoord i then 1 else 0
  let visibleFreeEqMatrix : Matrix basicXIdx (Fin n) ℝ :=
    fun i j ↦ if h : Sum.inl j ∉ Set.range basicCols₀ then Dx i.1 ⟨j, h⟩ else 0
  let visibleFreeIneqMatrix : Matrix basicZIdx (Fin n) ℝ :=
    fun i j ↦ if h : Sum.inl j ∉ Set.range basicCols₀ then Dx i.1 ⟨j, h⟩ else 0
  let Aeq₁ : Matrix basicXIdx (Fin n) ℝ := visibleBasicMatrix + visibleFreeEqMatrix
  let Beq₁ : Matrix basicXIdx zFree ℝ := fun i k ↦ Dz i.1 k
  let beq₁ : basicXIdx → ℝ := fun i ↦ rhs i.1
  let Aineq₁ : Matrix (basicZIdx ⊕ zFree) (Fin n) ℝ :=
    Matrix.fromRows visibleFreeIneqMatrix 0
  let Bineq₁ : Matrix (basicZIdx ⊕ zFree) zFree ℝ :=
    Matrix.fromRows (fun i k ↦ Dz i.1 k) (-1)
  let bineq₁ : basicZIdx ⊕ zFree → ℝ := Sum.elim (fun i ↦ rhs i.1) 0
  have hprojection_decomp :
      Prod.fst '' linear_extended_system Aeq₀ Beq₀ e₀
          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 =
        Prod.fst '' linear_extended_system Aeq₁ Beq₁ beq₁ Aineq₁ Bineq₁ bineq₁ := by
    ext x
    rw [mem_image_fst_iff, mem_image_fst_iff]
    constructor
    · rintro ⟨z, hz⟩
      rcases (mem_linear_extended_system_iff.mp hz) with ⟨hzEq, hzLe⟩
      let u : Fin r₀ → ℝ := fun i ↦ Sum.elim x z (basicCols₀ i)
      let xFreeVal : xFree → ℝ := fun j ↦ x j.1
      let zFreeVal : zFree → ℝ := fun k ↦ z k.1
      let w : xFree ⊕ zFree → ℝ := Sum.elim xFreeVal zFreeVal
      let orderedCoords : Fin r₀ ⊕ (xFree ⊕ zFree) → ℝ := Sum.elim u w
      -- Normalize the compressed witness to the basis-first coordinate order.
      have hsplitCoords :
          orderedCoords = fun s ↦ Sum.elim x z (basisOrder.symm s) := by
        simpa [u, xFreeVal, zFreeVal, w, orderedCoords] using
          basisOrderCoordinates_eq_split
            basicCols₀
            basisOrder
            hbasisOrder
            hbasisOrderXFree
            hbasisOrderZFree
            x
            z
      have hcoordTransport :
          (LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords = Sum.elim x z := by
        funext s
        simpa using congrFun hsplitCoords (basisOrder s)
      have hN₀eq : N₀ *ᵥ Sum.elim x z = e₀ := by
        simpa [← hsplitN₀, Matrix.fromCols_mulVec_sumElim] using hzEq
      have hN₁eq : N₁ *ᵥ orderedCoords = e₀ := by
        -- Reindexing the columns only permutes the ambient stacked coordinates.
        calc
          N₁ *ᵥ orderedCoords =
              fun i ↦
                (N₀ *ᵥ
                  ((LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords)) i := by
                simpa [N₁] using
                  reindexedMulVecApply N₀ (Equiv.refl _) basisOrder orderedCoords
          _ = N₀ *ᵥ Sum.elim x z := by rw [hcoordTransport]
          _ = e₀ := hN₀eq
      have huSolve :
          u = B⁻¹ *ᵥ (e₀ - C *ᵥ w) := by
        -- Solve the leading basic block once after the basis-first normalization.
        exact
          (Matrix.fromCols_mulVec_eq_iff_of_isUnit B C e₀ u w hbasicCols₀_unit).mp <|
            by simpa [orderedCoords, hN₁_split] using hN₁eq
      have hDw :
          D *ᵥ w = Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal := by
        simpa [D, hD_split, w] using
          (Matrix.fromCols_mulVec_sumElim Dx Dz xFreeVal zFreeVal)
      have huFormula :
          u = rhs - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) := by
        calc
          u = B⁻¹ *ᵥ (e₀ - C *ᵥ w) := huSolve
          _ = B⁻¹ *ᵥ e₀ - B⁻¹ *ᵥ (C *ᵥ w) := by rw [Matrix.mulVec_sub]
          _ = rhs - (B⁻¹ * C) *ᵥ w := by rw [← Matrix.mulVec_mulVec]
          _ = rhs - D *ᵥ w := by rfl
          _ = rhs - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) := by rw [hDw]
      have hvisibleBasicMul :
          visibleBasicMatrix *ᵥ x = fun i ↦ x (basicXCoord i) := by
        ext i
        change (fun j : Fin n ↦ if j = basicXCoord i then (1 : ℝ) else 0) ⬝ᵥ x =
          x (basicXCoord i)
        have hrow :
            (fun j : Fin n ↦ if j = basicXCoord i then (1 : ℝ) else 0) =
              Pi.single (basicXCoord i) (1 : ℝ) := by
          funext j
          by_cases h : j = basicXCoord i
          · subst h
            simp [Pi.single]
          · simp [Pi.single, h]
        rw [hrow]
        simpa using (single_one_dotProduct (basicXCoord i) x)
      let DxBasicX : Matrix basicXIdx xFree ℝ := fun i j ↦ Dx i.1 j
      let DxBasicZ : Matrix basicZIdx xFree ℝ := fun i j ↦ Dx i.1 j
      have hvisibleFreeEqMul :
          visibleFreeEqMatrix *ᵥ x = DxBasicX *ᵥ xFreeVal := by
        simpa [visibleFreeEqMatrix, xFreeVal, DxBasicX] using
          (Matrix.mulVec_zeroExtend_subtype
            (p := fun j : Fin n ↦ Sum.inl j ∉ Set.range basicCols₀)
            DxBasicX
            x)
      have hvisibleFreeIneqMul :
          visibleFreeIneqMatrix *ᵥ x = DxBasicZ *ᵥ xFreeVal := by
        simpa [visibleFreeIneqMatrix, xFreeVal, DxBasicZ] using
          (Matrix.mulVec_zeroExtend_subtype
            (p := fun j : Fin n ↦ Sum.inl j ∉ Set.range basicCols₀)
            DxBasicZ
            x)
      refine ⟨zFreeVal, ?_⟩
      refine mem_linear_extended_system_iff.mpr ?_
      constructor
      · -- Basic visible coordinates become equality rows after solving the basic block.
        ext i
        have huBasic : u i.1 = x (basicXCoord i) := by
          simpa [u, hbasicXCoord i] using rfl
        have hui :
            u i.1 = rhs i.1 - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
          simpa [hDw] using congrFun huFormula i.1
        have hBasicRow : (visibleBasicMatrix *ᵥ x) i = x (basicXCoord i) := by
          exact congrFun hvisibleBasicMul i
        have hFreeRow : (visibleFreeEqMatrix *ᵥ x) i = (Dx *ᵥ xFreeVal) i.1 := by
          simpa [DxBasicX, Matrix.mulVec] using congrFun hvisibleFreeEqMul i
        have hBeqRow : (Beq₁ *ᵥ zFreeVal) i = (Dz *ᵥ zFreeVal) i.1 := by
          rfl
        have hAeqDecomp :
            Aeq₁ *ᵥ x = visibleBasicMatrix *ᵥ x + visibleFreeEqMatrix *ᵥ x := by
          simpa [Aeq₁] using (Matrix.add_mulVec visibleBasicMatrix visibleFreeEqMatrix x)
        have hAeqRow :
            (Aeq₁ *ᵥ x) i = x (basicXCoord i) + (Dx *ᵥ xFreeVal) i.1 := by
          rw [show Aeq₁ *ᵥ x = visibleBasicMatrix *ᵥ x + visibleFreeEqMatrix *ᵥ x by
            exact hAeqDecomp]
          rw [Pi.add_apply, hBasicRow, hFreeRow]
        have hrow :
            (Aeq₁ *ᵥ x + Beq₁ *ᵥ zFreeVal) i =
              x (basicXCoord i) + ((Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1) := by
          rw [Pi.add_apply, hAeqRow, hBeqRow, Pi.add_apply]
          ring
        calc
          (Aeq₁ *ᵥ x + Beq₁ *ᵥ zFreeVal) i
              = x (basicXCoord i) + ((Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1) := hrow
          _ = rhs i.1 := by linarith [huBasic, hui]
          _ = beq₁ i := rfl
      · intro s
        rcases s with i | k
        · -- Basic auxiliary coordinates become substituted inequality rows.
          have huBasic : u i.1 = z (basicZCoord i) := by
            simpa [u, hbasicZCoord i] using rfl
          have hzBasic_nonneg : 0 ≤ u i.1 := by
            have hk : -(z (basicZCoord i)) ≤ 0 := by
              simpa [Matrix.neg_mulVec] using hzLe (basicZCoord i)
            linarith [huBasic, hk]
          have hui :
              u i.1 = rhs i.1 - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
            simpa [hDw] using congrFun huFormula i.1
          have hFreeRow : (visibleFreeIneqMatrix *ᵥ x) i = (Dx *ᵥ xFreeVal) i.1 := by
            simpa [DxBasicZ, Matrix.mulVec] using congrFun hvisibleFreeIneqMul i
          have hAineqRow :
              (Aineq₁ *ᵥ x) (Sum.inl i) = (Dx *ᵥ xFreeVal) i.1 := by
            simpa [Aineq₁, Matrix.fromRows_mulVec] using hFreeRow
          have hBineqRow :
              (Bineq₁ *ᵥ zFreeVal) (Sum.inl i) = (Dz *ᵥ zFreeVal) i.1 := by
            rfl
          have hrow :
              (Aineq₁ *ᵥ x + Bineq₁ *ᵥ zFreeVal) (Sum.inl i) =
                (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
            rw [Pi.add_apply, hAineqRow, hBineqRow, Pi.add_apply]
          calc
            (Aineq₁ *ᵥ x + Bineq₁ *ᵥ zFreeVal) (Sum.inl i)
                = (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := hrow
            _ ≤ rhs i.1 := by linarith [hzBasic_nonneg, hui]
            _ = bineq₁ (Sum.inl i) := rfl
        · -- Free auxiliary coordinates remain nonnegative rows.
          have hzFree_nonneg : 0 ≤ zFreeVal k := by
            have hk : -(z k.1) ≤ 0 := by
              simpa [zFreeVal, Matrix.neg_mulVec] using hzLe k.1
            linarith
          have hkLe : -zFreeVal k ≤ 0 := by linarith
          change ((0 : Matrix zFree (Fin n) ℝ) *ᵥ x +
            (-1 : Matrix zFree zFree ℝ) *ᵥ zFreeVal) k ≤ 0
          simpa [Pi.add_apply, Matrix.neg_mulVec] using hkLe
    · rintro ⟨zFreeVal, hz⟩
      rcases (mem_linear_extended_system_iff.mp hz) with ⟨hzEq, hzLe⟩
      let xFreeVal : xFree → ℝ := fun j ↦ x j.1
      let w : xFree ⊕ zFree → ℝ := Sum.elim xFreeVal zFreeVal
      let u : Fin r₀ → ℝ := rhs - D *ᵥ w
      let orderedCoords : Fin r₀ ⊕ (xFree ⊕ zFree) → ℝ := Sum.elim u w
      let z : Fin nr → ℝ := fun k ↦ orderedCoords (basisOrder (Sum.inr k))
      -- Read the packaged direct system back into the same solved basic-block normal form.
      have hDw :
          D *ᵥ w = Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal := by
        simpa [D, hD_split, w] using
          (Matrix.fromCols_mulVec_sumElim Dx Dz xFreeVal zFreeVal)
      have hvisibleBasicMul :
          visibleBasicMatrix *ᵥ x = fun i ↦ x (basicXCoord i) := by
        ext i
        change (fun j : Fin n ↦ if j = basicXCoord i then (1 : ℝ) else 0) ⬝ᵥ x =
          x (basicXCoord i)
        have hrow :
            (fun j : Fin n ↦ if j = basicXCoord i then (1 : ℝ) else 0) =
              Pi.single (basicXCoord i) (1 : ℝ) := by
          funext j
          by_cases h : j = basicXCoord i
          · subst h
            simp [Pi.single]
          · simp [Pi.single, h]
        rw [hrow]
        simpa using (single_one_dotProduct (basicXCoord i) x)
      let DxBasicX : Matrix basicXIdx xFree ℝ := fun i j ↦ Dx i.1 j
      let DxBasicZ : Matrix basicZIdx xFree ℝ := fun i j ↦ Dx i.1 j
      have hvisibleFreeEqMul :
          visibleFreeEqMatrix *ᵥ x = DxBasicX *ᵥ xFreeVal := by
        simpa [visibleFreeEqMatrix, xFreeVal, DxBasicX] using
          (Matrix.mulVec_zeroExtend_subtype
            (p := fun j : Fin n ↦ Sum.inl j ∉ Set.range basicCols₀)
            DxBasicX
            x)
      have hvisibleFreeIneqMul :
          visibleFreeIneqMatrix *ᵥ x = DxBasicZ *ᵥ xFreeVal := by
        simpa [visibleFreeIneqMatrix, xFreeVal, DxBasicZ] using
          (Matrix.mulVec_zeroExtend_subtype
            (p := fun j : Fin n ↦ Sum.inl j ∉ Set.range basicCols₀)
            DxBasicZ
            x)
      have huBasicX :
          ∀ i : basicXIdx, u i.1 = x (basicXCoord i) := by
        intro i
        have hBasicRow : (visibleBasicMatrix *ᵥ x) i = x (basicXCoord i) := by
          exact congrFun hvisibleBasicMul i
        have hFreeRow : (visibleFreeEqMatrix *ᵥ x) i = (Dx *ᵥ xFreeVal) i.1 := by
          simpa [DxBasicX, Matrix.mulVec] using congrFun hvisibleFreeEqMul i
        have hBeqRow : (Beq₁ *ᵥ zFreeVal) i = (Dz *ᵥ zFreeVal) i.1 := by
          rfl
        have hAeqDecomp :
            Aeq₁ *ᵥ x = visibleBasicMatrix *ᵥ x + visibleFreeEqMatrix *ᵥ x := by
          simpa [Aeq₁] using (Matrix.add_mulVec visibleBasicMatrix visibleFreeEqMatrix x)
        have hAeqRow :
            (Aeq₁ *ᵥ x) i = x (basicXCoord i) + (Dx *ᵥ xFreeVal) i.1 := by
          rw [show Aeq₁ *ᵥ x = visibleBasicMatrix *ᵥ x + visibleFreeEqMatrix *ᵥ x by
            exact hAeqDecomp]
          rw [Pi.add_apply, hBasicRow, hFreeRow]
        have hrow :
            (Aeq₁ *ᵥ x + Beq₁ *ᵥ zFreeVal) i =
              x (basicXCoord i) + ((Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1) := by
          rw [Pi.add_apply, hAeqRow, hBeqRow, Pi.add_apply]
          ring
        have hui :
            u i.1 = rhs i.1 - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
          simpa [u, hDw] using rfl
        have hiEq :
            (Aeq₁ *ᵥ x + Beq₁ *ᵥ zFreeVal) i = rhs i.1 := by
          simpa [beq₁] using congrFun hzEq i
        linarith [hrow, hui, hiEq]
      have huBasicZ_nonneg :
          ∀ i : basicZIdx, 0 ≤ u i.1 := by
        intro i
        have hFreeRow : (visibleFreeIneqMatrix *ᵥ x) i = (Dx *ᵥ xFreeVal) i.1 := by
          simpa [DxBasicZ, Matrix.mulVec] using congrFun hvisibleFreeIneqMul i
        have hAineqRow :
            (Aineq₁ *ᵥ x) (Sum.inl i) = (Dx *ᵥ xFreeVal) i.1 := by
          simpa [Aineq₁, Matrix.fromRows_mulVec] using hFreeRow
        have hBineqRow :
            (Bineq₁ *ᵥ zFreeVal) (Sum.inl i) = (Dz *ᵥ zFreeVal) i.1 := by
          rfl
        have hrow :
            (Aineq₁ *ᵥ x + Bineq₁ *ᵥ zFreeVal) (Sum.inl i) =
              (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
          rw [Pi.add_apply, hAineqRow, hBineqRow, Pi.add_apply]
        have hui :
            u i.1 = rhs i.1 - (Dx *ᵥ xFreeVal + Dz *ᵥ zFreeVal) i.1 := by
          simpa [u, hDw] using rfl
        have hiLe :
            (Aineq₁ *ᵥ x + Bineq₁ *ᵥ zFreeVal) (Sum.inl i) ≤ rhs i.1 := by
          simpa [bineq₁] using hzLe (Sum.inl i)
        linarith [hrow, hui, hiLe]
      have hzFree_nonneg :
          ∀ k : zFree, 0 ≤ zFreeVal k := by
        intro k
        have hk : -zFreeVal k ≤ 0 := by
          have h := hzLe (Sum.inr k)
          change ((0 : Matrix zFree (Fin n) ℝ) *ᵥ x +
            (-1 : Matrix zFree zFree ℝ) *ᵥ zFreeVal) k ≤ 0 at h
          simpa [Pi.add_apply, Matrix.neg_mulVec] using h
        linarith
      have huSolve :
          u = B⁻¹ *ᵥ (e₀ - C *ᵥ w) := by
        calc
          u = rhs - D *ᵥ w := by rfl
          _ = B⁻¹ *ᵥ e₀ - (B⁻¹ * C) *ᵥ w := by rfl
          _ = B⁻¹ *ᵥ e₀ - B⁻¹ *ᵥ (C *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
          _ = B⁻¹ *ᵥ (e₀ - C *ᵥ w) := by rw [Matrix.mulVec_sub]
      have hN₁eq : N₁ *ᵥ orderedCoords = e₀ := by
        simpa [orderedCoords, hN₁_split] using
          (Matrix.fromCols_mulVec_eq_iff_of_isUnit B C e₀ u w hbasicCols₀_unit).mpr huSolve
      have hcoordTransport :
          (LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords = Sum.elim x z := by
        funext s
        rcases s with j | k
        · by_cases hj : Sum.inl j ∈ Set.range basicCols₀
          · rcases hj with ⟨i, hi⟩
            let ibasic : basicXIdx := ⟨i, ⟨j, hi⟩⟩
            have hibasicOrder : basisOrder (Sum.inl j) = Sum.inl i := by
              simpa [hi] using hbasisOrder i
            have hcoordEq : basicXCoord ibasic = j := by
              apply Sum.inl.inj
              calc
                Sum.inl (basicXCoord ibasic) = basicCols₀ ibasic.1 := by
                  simpa [ibasic] using (hbasicXCoord ibasic).symm
                _ = Sum.inl j := hi
            calc
              (LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords (Sum.inl j)
                  = orderedCoords (basisOrder (Sum.inl j)) := rfl
              _ = orderedCoords (Sum.inl i) := by rw [hibasicOrder]
              _ = u i := rfl
              _ = x (basicXCoord ibasic) := by simpa [ibasic] using huBasicX ibasic
              _ = x j := by rw [hcoordEq]
              _ = Sum.elim x z (Sum.inl j) := rfl
          · let jFree : xFree := ⟨j, hj⟩
            calc
              (LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords (Sum.inl j)
                  = orderedCoords (basisOrder (Sum.inl j)) := rfl
              _ = orderedCoords (Sum.inr (Sum.inl jFree)) := by
                    rw [show basisOrder (Sum.inl j) = Sum.inr (Sum.inl jFree) by
                      simpa [jFree] using hbasisOrderXFree jFree]
              _ = w (Sum.inl jFree) := rfl
              _ = x j := rfl
              _ = Sum.elim x z (Sum.inl j) := rfl
        · calc
            (LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords (Sum.inr k)
                = orderedCoords (basisOrder (Sum.inr k)) := rfl
            _ = z k := rfl
            _ = Sum.elim x z (Sum.inr k) := rfl
      have hN₀eq : N₀ *ᵥ Sum.elim x z = e₀ := by
        -- Undo the basis-first reindexing after solving the leading block.
        calc
          N₀ *ᵥ Sum.elim x z =
              fun i ↦
                (N₀ *ᵥ
                  ((LinearEquiv.funCongrLeft ℝ ℝ basisOrder) orderedCoords)) i := by
                rw [hcoordTransport]
          _ = N₁ *ᵥ orderedCoords := by
                symm
                simpa [N₁] using
                  reindexedMulVecApply N₀ (Equiv.refl _) basisOrder orderedCoords
          _ = e₀ := hN₁eq
      refine ⟨z, ?_⟩
      refine mem_linear_extended_system_iff.mpr ?_
      constructor
      · -- The reconstructed stacked coordinates satisfy the compressed equality block.
        simpa [← hsplitN₀, Matrix.fromCols_mulVec_sumElim] using hN₀eq
      · intro k
        by_cases hk : Sum.inr k ∈ Set.range basicCols₀
        · rcases hk with ⟨i, hi⟩
          let ibasic : basicZIdx := ⟨i, ⟨k, hi⟩⟩
          have hkval : z k = u i := by
            calc
              z k = orderedCoords (basisOrder (Sum.inr k)) := rfl
              _ = orderedCoords (Sum.inl i) := by
                    rw [show basisOrder (Sum.inr k) = Sum.inl i by simpa [hi] using hbasisOrder i]
              _ = u i := rfl
          have hu_nonneg : 0 ≤ u i := by
            simpa [ibasic] using huBasicZ_nonneg ibasic
          have hz_nonneg : 0 ≤ z k := by
            rw [hkval]
            exact hu_nonneg
          simpa [Matrix.neg_mulVec] using neg_nonpos.mpr hz_nonneg
        · let kFree : zFree := ⟨k, hk⟩
          have hkval : z k = zFreeVal kFree := by
            calc
              z k = orderedCoords (basisOrder (Sum.inr k)) := rfl
              _ = orderedCoords (Sum.inr (Sum.inr kFree)) := by
                    rw [show basisOrder (Sum.inr k) = Sum.inr (Sum.inr kFree) by
                      simpa [kFree] using hbasisOrderZFree kFree]
              _ = w (Sum.inr kFree) := rfl
              _ = zFreeVal kFree := rfl
          have hz_nonneg : 0 ≤ z k := by
            rw [hkval]
            exact hzFree_nonneg kFree
          simpa [Matrix.neg_mulVec] using neg_nonpos.mpr hz_nonneg
  have hprojection_reindex :
      Prod.fst '' linear_extended_system Aeq₁ Beq₁ beq₁ Aineq₁ Bineq₁ bineq₁ =
        Prod.fst ''
          linear_extended_system
            (Matrix.reindex (Fintype.equivFin basicXIdx) (Equiv.refl _) Aeq₁)
            (Matrix.reindex (Fintype.equivFin basicXIdx) (Fintype.equivFin zFree) Beq₁)
            (fun i ↦ beq₁ ((Fintype.equivFin basicXIdx).symm i))
            (Matrix.reindex (Fintype.equivFin (basicZIdx ⊕ zFree)) (Equiv.refl _) Aineq₁)
            (Matrix.reindex (Fintype.equivFin (basicZIdx ⊕ zFree)) (Fintype.equivFin zFree) Bineq₁)
            (fun i ↦ bineq₁ ((Fintype.equivFin (basicZIdx ⊕ zFree)).symm i)) := by
    -- Only the row and auxiliary owners are reindexed to `Fin`; the visible owner stays fixed.
    have hRefl : ⇑(LinearEquiv.refl ℝ (Fin n → ℝ)) = id := by
      funext x
      exact LinearEquiv.refl_apply x
    simpa [hRefl, Set.image_id] using
      (reindexVisibleCoordinates_image_linear_extended_formulation
        (n := n)
        (eα := Equiv.refl (Fin n))
        Aeq₁ Beq₁ beq₁ Aineq₁ Bineq₁ bineq₁)
  have hconstraints :
      Fintype.card basicXIdx + Fintype.card (basicZIdx ⊕ zFree) ≤ n + nr := by
    have hbasicX_le : Fintype.card basicXIdx ≤ n := basicVisibleIndexCard_le basicCols₀
    have haux_card : Fintype.card (basicZIdx ⊕ zFree) = nr :=
      auxiliaryBasicAndFree_card_eq basicCols₀
    omega
  have hvariables : n + Fintype.card zFree ≤ n + nr := by
    have hzFree_le : Fintype.card zFree ≤ nr := by
      simpa using
        (Fintype.card_le_of_injective (fun k : zFree ↦ k.1)
          fun _ _ h => Subtype.ext h)
    omega
  refine ⟨Fintype.card basicXIdx, Fintype.card (basicZIdx ⊕ zFree), Fintype.card zFree,
    hconstraints, hvariables,
    Matrix.reindex (Fintype.equivFin basicXIdx) (Equiv.refl _) Aeq₁,
    Matrix.reindex (Fintype.equivFin basicXIdx) (Fintype.equivFin zFree) Beq₁,
    (fun i ↦ beq₁ ((Fintype.equivFin basicXIdx).symm i)),
    Matrix.reindex (Fintype.equivFin (basicZIdx ⊕ zFree)) (Equiv.refl _) Aineq₁,
    Matrix.reindex (Fintype.equivFin (basicZIdx ⊕ zFree)) (Fintype.equivFin zFree) Bineq₁,
    (fun i ↦ bineq₁ ((Fintype.equivFin (basicZIdx ⊕ zFree)).symm i)), ?_⟩
  exact hproj₀.trans (hprojection_decomp.trans hprojection_reindex)
