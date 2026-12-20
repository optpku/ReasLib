/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Histories and storage for finite-memory ADMM

A newest-first history of state pairs determines a residual from adjacent
states and graph positions and normals for the two convex blocks. The supply
combines current graph pairings, a squared residual term and weighted pairings
between the current and lagged graph points.

The storage functional adds a quadratic form in the state history to signed
tail sums of lag weights multiplied by stored function values. The module
also defines graph data at the interpolation origin and gives coordinate
formulas for the history operators.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

@[expose] public section

open scoped BigOperators NNReal

namespace ADMM.FiniteMemory

universe u

noncomputable section

/-- The two convex-function blocks occurring in a finite-memory ADMM certificate. -/
inductive Block
  | F
  | J
  deriving DecidableEq

/-- The constructors of `Block` in constructor index order. -/
protected abbrev Block.enumList : List Block := [Block.F, Block.J]

protected theorem Block.enumList_getElem?_ctorIdx_eq (x : Block) :
    Block.enumList[Block.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Block.enumList_nodup : Block.enumList.Nodup := by
  apply List.Nodup.of_map Block.ctorIdx
  change ([0, 1] : List Nat).Nodup
  decide

instance instFintypeBlock : Fintype Block where
  elems := Finset.mk (Block.enumList : Multiset Block)
    (Multiset.coe_nodup.mpr Block.enumList_nodup)
  complete x :=
    Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨Block.ctorIdx x, Block.enumList_getElem?_ctorIdx_eq x⟩))

/-- The residual `r_j = w_j - w_{j+1}` of a newest-first state history. -/
def residual {ℓ : ℕ} {E : Type u} [AddGroup E]
    (Z : (Fin (ℓ + 2) × Fin 2) → E) (j : Fin (ℓ + 1)) : E :=
  Z (j.castSucc, 1) - Z (j.succ, 1)

/-- Evaluation formula for a residual in newest-first coordinates. -/
theorem residual_apply {ℓ : ℕ} {E : Type u} [AddGroup E]
    (Z : (Fin (ℓ + 2) × Fin 2) → E) (j : Fin (ℓ + 1)) :
    residual Z j = Z (j.castSucc, 1) - Z (j.succ, 1) := by
  -- Unfolding exposes exactly the two adjacent newest-first coordinates.
  rfl

/-- The graph position `q_j` for `F`, and `η_j` for `J`. -/
def graphPosition {ℓ : ℕ} {E : Type u} [AddGroup E]
    (b : Block) (Z : (Fin (ℓ + 2) × Fin 2) → E) (j : Fin (ℓ + 1)) : E :=
  match b with
  | .F => Z (j.castSucc, 0) + residual Z j
  | .J => Z (j.castSucc, 0)

/-- Evaluation formula for the blockwise graph position. -/
theorem graphPosition_apply {ℓ : ℕ} {E : Type u} [AddGroup E]
    (b : Block) (Z : (Fin (ℓ + 2) × Fin 2) → E) (j : Fin (ℓ + 1)) :
    graphPosition b Z j = match b with
      | .F => Z (j.castSucc, 0) + residual Z j
      | .J => Z (j.castSucc, 0) := by
  -- The block split is the defining split of the graph position.
  rfl

/-- The graph normal `a_j` for `F`, and `c_j` for `J`. -/
def graphNormal {ℓ : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (b : Block) (Z : (Fin (ℓ + 2) × Fin 2) → E)
    (j : Fin (ℓ + 1)) : E :=
  match b with
  | .F => Z (j.succ, 0) - γ • Z (j.succ, 1) - graphPosition .F Z j
  | .J => γ • Z (j.succ, 1) + residual Z j

/-- Evaluation formula for the blockwise graph normal. -/
theorem graphNormal_apply {ℓ : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (b : Block) (Z : (Fin (ℓ + 2) × Fin 2) → E)
    (j : Fin (ℓ + 1)) :
    graphNormal γ b Z j = match b with
      | .F => Z (j.succ, 0) - γ • Z (j.succ, 1) - graphPosition .F Z j
      | .J => γ • Z (j.succ, 1) + residual Z j := by
  -- The block split is the defining split of the graph normal.
  rfl

/-- The signed coefficient
`h_{b,j} = ∑ d, (λ_{b,-d} - λ_{b,d})` contributed by all lags after `j`. -/
def lagCoefficient {ℓ : ℕ} (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (b : Block) (j : Fin ℓ) : ℝ :=
  ∑ d : Fin ℓ, if j ≤ d then (lagMinus b d : ℝ) - lagPlus b d else 0

/-- Evaluation formula for `lagCoefficient`, where `d : Fin ℓ` represents the
one-based lag `d + 1`. -/
theorem lagCoefficient_apply {ℓ : ℕ} (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (b : Block) (j : Fin ℓ) :
    lagCoefficient lagMinus lagPlus b j =
      ∑ d : Fin ℓ, if j ≤ d then (lagMinus b d : ℝ) - lagPlus b d else 0 := by
  -- The displayed tail sum is the definition of the signed lag coefficient.
  rfl

/-- For memory two, the first coefficient is the sum of both signed lag differences,
and the second coefficient is the second signed lag difference. -/
theorem lagCoefficient_two (lagMinus lagPlus : Block → Fin 2 → NNReal) (b : Block) :
    let δ (d : Fin 2) : ℝ := (lagMinus b d : ℝ) - lagPlus b d
    (lagCoefficient lagMinus lagPlus b 0, lagCoefficient lagMinus lagPlus b 1) =
      (δ 0 + δ 1, δ 1) := by
  simp [lagCoefficient_apply, Fin.sum_univ_two, show ¬ (1 : Fin 2) ≤ 0 by decide]
  ring

/-- The ADMM finite-memory supply on a newest-first history of `ℓ + 2` state pairs. -/
def supply {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ ω ε : ℝ) (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (Z : (Fin (ℓ + 2) × Fin 2) → E) : ℝ :=
  ω * (inner ℝ (graphNormal γ .F Z 0) (graphPosition .F Z 0) +
    inner ℝ (graphNormal γ .J Z 0) (graphPosition .J Z 0)) +
  ε * ‖residual Z 0‖ ^ 2 +
  ∑ b : Block, ∑ d : Fin ℓ,
    ((lagMinus b d : ℝ) *
        inner ℝ (graphNormal γ b Z 0) (graphPosition b Z 0 - graphPosition b Z d.succ) +
      (lagPlus b d : ℝ) *
        inner ℝ (graphNormal γ b Z d.succ) (graphPosition b Z d.succ - graphPosition b Z 0))

/-- The complete expansion of the finite-memory supply. -/
theorem supply_apply {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (Z : (Fin (ℓ + 2) × Fin 2) → E) :
    supply γ ω ε lagMinus lagPlus Z =
      ω * (inner ℝ (graphNormal γ .F Z 0) (graphPosition .F Z 0) +
        inner ℝ (graphNormal γ .J Z 0) (graphPosition .J Z 0)) +
      ε * ‖residual Z 0‖ ^ 2 +
      ∑ b : Block, ∑ d : Fin ℓ,
        ((lagMinus b d : ℝ) *
            inner ℝ (graphNormal γ b Z 0)
              (graphPosition b Z 0 - graphPosition b Z d.succ) +
          (lagPlus b d : ℝ) *
            inner ℝ (graphNormal γ b Z d.succ)
              (graphPosition b Z d.succ - graphPosition b Z 0)) := by
  -- Unfolding records the current merit, residual, and all lagged pairings.
  rfl

/-- Evaluation of `P ⊗ I` on a finite history in a real inner-product space. -/
def quadraticStorage {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → E) : ℝ :=
  ∑ i, ∑ j, P i j * inner ℝ (Z i) (Z j)

/-- The quadratic-storage formula is the matrix quadratic form with inner-product entries. -/
theorem quadraticStorage_apply {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → E) :
    quadraticStorage P Z = ∑ i, ∑ j, P i j * inner ℝ (Z i) (Z j) := by
  -- The storage quadratic is defined by this double contraction.
  rfl

/-- The candidate storage `U = V + H`, with function values ordered by block and newest first. -/
def storage {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → E) (Φ : Block → Fin ℓ → ℝ) : ℝ :=
  quadraticStorage P Z +
    ∑ b : Block, ∑ j : Fin ℓ, lagCoefficient lagMinus lagPlus b j * Φ b j

/-- The storage decomposes as its quadratic and signed function-value parts. -/
theorem storage_def {ℓ : ℕ} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → E) (Φ : Block → Fin ℓ → ℝ) :
    storage lagMinus lagPlus P Z Φ = quadraticStorage P Z +
      ∑ b : Block, ∑ j : Fin ℓ,
        lagCoefficient lagMinus lagPlus b j * Φ b j := by
  -- The two displayed summands are precisely the fields of the storage definition.
  rfl

/-- A graph position, extended by zero to the interpolation origin. -/
def interpolationPosition {ℓ : ℕ} (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) : ℝ :=
  match i with
  | none => 0
  | some j => match b with
    | .F => Z (j.castSucc, 0) + Z (j.castSucc, 1) - Z (j.succ, 1)
    | .J => Z (j.castSucc, 0)

/-- Evaluation formula for a scalar interpolation position, with the origin mapped to zero. -/
theorem interpolationPosition_apply {ℓ : ℕ} (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    interpolationPosition b i Z = match i with
      | none => 0
      | some j => match b with
        | .F => Z (j.castSucc, 0) + Z (j.castSucc, 1) - Z (j.succ, 1)
        | .J => Z (j.castSucc, 0) := by
  -- Splitting the optional interpolation index gives the origin and generated cases.
  rfl

/-- A graph normal, extended by zero to the interpolation origin. -/
def interpolationNormal {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) : ℝ :=
  match i with
  | none => 0
  | some j => match b with
    | .F => Z (j.succ, 0) - γ * Z (j.succ, 1) - interpolationPosition .F i Z
    | .J => γ * Z (j.succ, 1) + Z (j.castSucc, 1) - Z (j.succ, 1)

/-- Evaluation formula for a scalar interpolation normal, with the origin mapped to zero. -/
theorem interpolationNormal_apply {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    interpolationNormal γ b i Z = match i with
      | none => 0
      | some j => match b with
        | .F => Z (j.succ, 0) - γ * Z (j.succ, 1) - interpolationPosition .F i Z
        | .J => γ * Z (j.succ, 1) + Z (j.castSucc, 1) - Z (j.succ, 1) := by
  -- Splitting the optional interpolation index gives the origin and generated cases.
  rfl

end

end ADMM.FiniteMemory

open ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- Coordinate extraction commutes with residuals. -/
theorem residual_coordinate {m ℓ : ℕ}
    (Z : (Fin (ℓ + 2) × Fin 2) → Fin m → ℝ) (j : Fin (ℓ + 1)) (a : Fin m) :
    FiniteMemory.residual (fun i ↦ Z i a) j = FiniteMemory.residual Z j a := rfl

/-- Coordinate extraction commutes with the history graph position. -/
theorem graphPosition_coordinate {m ℓ : ℕ}
    (Z : (Fin (ℓ + 2) × Fin 2) → Fin m → ℝ) (b : Block)
    (j : Fin (ℓ + 1)) (a : Fin m) :
    graphPosition b (fun i ↦ Z i a) j = graphPosition b Z j a := by
  cases b <;> rfl

/-- Coordinate extraction commutes with the history graph normal. -/
theorem graphNormal_coordinate {m ℓ : ℕ}
    (Z : (Fin (ℓ + 2) × Fin 2) → Fin m → ℝ) (γ : ℝ) (b : Block)
    (j : Fin (ℓ + 1)) (a : Fin m) :
    graphNormal γ b (fun i ↦ Z i a) j = graphNormal γ b Z j a := by
  cases b <;> rfl

end ADMM.ConvergenceProof
