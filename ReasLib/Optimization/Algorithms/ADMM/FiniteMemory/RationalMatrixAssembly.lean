/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalReconstruction
import Mathlib.Tactic.Ring

/-!
# Matrix formulas for rational finite-memory certificates

Polarization gives coordinate formulas for the storage, interpolation, and supply
quadratic forms. Grouping directed interpolation terms by their shared normal
expresses the lower matrix using weighted position differences. The supply matrix
and its action on constant histories split into graph, residual, and directed lag
terms. Zero-padded embeddings of the storage matrix in consecutive history
windows give the storage difference in the descent matrix.
-/

@[expose] public section

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.MatrixAssembly

universe u v

/-- The sum over ADMM blocks is the sum of the contributions from `F` and `J`. -/
theorem sum_block {α : Type v} [AddCommMonoid α] (f : Block → α) :
    (∑ b : Block, f b) = f .F + f .J := by
  change f .F + (f .J + 0) = _
  simp only [add_zero]

/-- A coordinate vector, in the orientation used by rational polarization. -/
def unitVector {ι : Type u} [DecidableEq ι] (i : ι) : ι → ℚ :=
  fun k ↦ if k = i then 1 else 0

/-- The rational coordinate unit vector at `i` takes value `1` at `i` and `0` elsewhere. -/
@[simp] theorem unitVector_apply {ι : Type u} [DecidableEq ι] (i j : ι) :
    unitVector i j = if j = i then (1 : ℚ) else 0 := rfl

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Polarization is additive, including for expressions not yet bundled as forms. -/
theorem polar_add (f g : (ι → ℚ) → ℚ) :
    matrixOfQuadratic (fun x ↦ f x + g x) = matrixOfQuadratic f + matrixOfQuadratic g := by
  ext i j
  simp only [matrixOfQuadratic, Matrix.add_apply]
  ring

/-- Subtraction distributes through rational polarization. -/
theorem polar_sub (f g : (ι → ℚ) → ℚ) :
    matrixOfQuadratic (fun x ↦ f x - g x) = matrixOfQuadratic f - matrixOfQuadratic g := by
  ext i j
  simp only [matrixOfQuadratic, Matrix.sub_apply]
  ring

/-- Rational scalar multiplication distributes through polarization. -/
theorem polar_smul (a : ℚ) (f : (ι → ℚ) → ℚ) :
    matrixOfQuadratic (fun x ↦ a * f x) = a • matrixOfQuadratic f := by
  ext i j
  simp only [matrixOfQuadratic, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Finite weighted quadratic sums can be polarized term by term. -/
theorem polar_sum {α : Type v} (s : Finset α) (f : α → (ι → ℚ) → ℚ) :
    matrixOfQuadratic (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, matrixOfQuadratic (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [matrixOfQuadratic]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [polar_add, ih]

/-- A product of additive coordinate forms polarizes to a symmetric outer product. -/
theorem polar_mul (f g : (ι → ℚ) → ℚ)
    (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (i j : ι) :
    matrixOfQuadratic (fun x ↦ f x * g x) i j =
      (f (unitVector i) * g (unitVector j) +
        f (unitVector j) * g (unitVector i)) / 2 := by
  change (f (unitVector i + unitVector j) * g (unitVector i + unitVector j) -
    f (unitVector i) * g (unitVector i) - f (unitVector j) * g (unitVector j)) / 2 = _
  rw [hf, hg]
  ring

/-- The storage matrix is recovered by polarization up to its symmetric part. -/
theorem polar_storage {k : ℕ}
    (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (i j : Fin k × Fin 2) :
    matrixOfQuadratic (quadraticStorage P) i j = (P i j + P j i) / 2 := by
  simp [matrixOfQuadratic, quadraticStorage_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

/-- Interpolation positions are additive in the history. -/
theorem interpolationPosition_add {ℓ : ℕ} (b : Block) (i : Option (Fin ℓ))
    (x y : (Fin (ℓ + 1) × Fin 2) → ℚ) :
    interpolationPosition b i (x + y) =
      interpolationPosition b i x + interpolationPosition b i y := by
  cases i with
  | none => simp [interpolationPosition]
  | some i => cases b <;> simp [interpolationPosition, Pi.add_apply] <;> ring

/-- Interpolation normals are additive in the history. -/
theorem interpolationNormal_add {ℓ : ℕ} (γ : ℚ) (b : Block) (i : Option (Fin ℓ))
    (x y : (Fin (ℓ + 1) × Fin 2) → ℚ) :
    interpolationNormal γ b i (x + y) =
      interpolationNormal γ b i x + interpolationNormal γ b i y := by
  cases i with
  | none => simp [interpolationNormal]
  | some i => cases b <;> simp [interpolationNormal, interpolationPosition, Pi.add_apply] <;> ring

/-- One directed interpolation term has a sparse two-coordinate matrix formula. -/
theorem polar_interpolation {ℓ : ℕ} (γ : ℚ) (b : Block) (a d : Option (Fin ℓ))
    (i j : Fin (ℓ + 1) × Fin 2) :
    matrixOfQuadratic (fun x ↦ -interpolationNormal γ b d x *
      (interpolationPosition b a x - interpolationPosition b d x)) i j =
      -(interpolationNormal γ b d (unitVector i) *
          (interpolationPosition b a (unitVector j) - interpolationPosition b d (unitVector j)) +
        interpolationNormal γ b d (unitVector j) *
          (interpolationPosition b a (unitVector i) - interpolationPosition b d (unitVector i))) / 2 := by
  rw [polar_mul]
  · ring
  · intro x y
    rw [interpolationNormal_add]
    ring
  · intro x y
    rw [interpolationPosition_add, interpolationPosition_add]
    ring

/-- The matrix contribution of one directed interpolation inequality. -/
def interpolationEntry {ℓ : ℕ} (γ : ℚ) (b : Block) (a d : Option (Fin ℓ))
    (i j : Fin (ℓ + 1) × Fin 2) : ℚ :=
  -(interpolationNormal γ b d (unitVector i) *
      (interpolationPosition b a (unitVector j) - interpolationPosition b d (unitVector j)) +
    interpolationNormal γ b d (unitVector j) *
      (interpolationPosition b a (unitVector i) - interpolationPosition b d (unitVector i))) / 2

/-- Weighted position difference for one interpolation normal. -/
def interpolationMoment {ℓ : ℕ} (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → ℚ)
    (b : Block) (d : Option (Fin ℓ)) (i : Fin (ℓ + 1) × Fin 2) : ℚ :=
  ∑ a : Option (Fin ℓ), μ b a d *
    (interpolationPosition b a (unitVector i) - interpolationPosition b d (unitVector i))

/-- Columnwise interpolation summation keeps the sparse normal outside the sum. -/
theorem interpolation_column {ℓ : ℕ} (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → ℚ)
    (γ : ℚ) (b : Block) (d : Option (Fin ℓ)) (i j : Fin (ℓ + 1) × Fin 2) :
    (∑ a : Option (Fin ℓ), μ b a d * interpolationEntry γ b a d i j) =
      -(interpolationNormal γ b d (unitVector i) * interpolationMoment μ b d j +
        interpolationNormal γ b d (unitVector j) * interpolationMoment μ b d i) / 2 := by
  have term (a : Option (Fin ℓ)) :
      μ b a d * interpolationEntry γ b a d i j =
      -((interpolationNormal γ b d (unitVector i) *
          (μ b a d * (interpolationPosition b a (unitVector j) -
            interpolationPosition b d (unitVector j)))) +
        (interpolationNormal γ b d (unitVector j) *
          (μ b a d * (interpolationPosition b a (unitVector i) -
            interpolationPosition b d (unitVector i))))) / 2 := by
    unfold interpolationEntry
    ring
  simp_rw [term]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, interpolationMoment]

/-- Reorder all directed interpolation terms by their shared normal. -/
theorem interpolation_gap_factored {ℓ : ℕ}
    (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → ℚ)
    (γ : ℚ) (i j : Fin (ℓ + 1) × Fin 2) :
    (∑ b : Block, ∑ a : Option (Fin ℓ), ∑ d : Option (Fin ℓ),
      μ b a d * interpolationEntry γ b a d i j) =
    ∑ b : Block, ∑ d : Option (Fin ℓ),
      -(interpolationNormal γ b d (unitVector i) * interpolationMoment μ b d j +
        interpolationNormal γ b d (unitVector j) * interpolationMoment μ b d i) / 2 := by
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  simp only [interpolation_column]

/-- A cheap coordinate matrix for the current-pair squared norm. -/
def currentPairMatrix (ℓ : ℕ) : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℚ :=
  matrixOfQuadratic (fun Z ↦ Z (0, 0) ^ 2 + Z (0, 1) ^ 2)

/-- Each entry of the current-pair squared-norm matrix is the sum of the products of
the coordinate vector values at the two current coordinates. -/
theorem currentPairMatrix_apply {ℓ : ℕ} (i j : Fin (ℓ + 1) × Fin 2) :
    currentPairMatrix ℓ i j = unitVector i (0, 0) * unitVector j (0, 0) +
      unitVector i (0, 1) * unitVector j (0, 1) := by
  change (((unitVector i (0, 0) + unitVector j (0, 0)) ^ 2 +
      (unitVector i (0, 1) + unitVector j (0, 1)) ^ 2) -
    (unitVector i (0, 0) ^ 2 + unitVector i (0, 1) ^ 2) -
    (unitVector j (0, 0) ^ 2 + unitVector j (0, 1) ^ 2)) / 2 = _
  ring

/-- The lower matrix can be checked from cached storage and interpolation tables,
without reevaluating the entire quadratic construction at each entry. -/
theorem lowerMatrix_factored {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (i j : Fin (ℓ + 1) × Fin 2) :
    lowerMatrix c e i j =
      (storageMatrix c e i j + storageMatrix c e j i) / 2 -
        (∑ b : Block, ∑ a : Option (Fin ℓ), ∑ d : Option (Fin ℓ),
          reconstructMu c b a d * interpolationEntry (endpointGamma c e) b a d i j) -
        c.zeta * currentPairMatrix ℓ i j := by
  unfold lowerMatrix
  simp_rw [polar_sub, polar_sum, polar_smul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    polar_storage, polar_interpolation, interpolationEntry, currentPairMatrix]

/-- A symmetric outer-product entry of two coordinate forms. -/
def productEntry (f g : (ι → ℚ) → ℚ) (i j : ι) : ℚ :=
  (f (unitVector i) * g (unitVector j) + f (unitVector j) * g (unitVector i)) / 2

/-- At each block and history index, the rational graph position is additive in the history. -/
theorem graphPosition_add {ℓ : ℕ} (b : Block) (d : Fin (ℓ + 1))
    (x y : (Fin (ℓ + 2) × Fin 2) → ℚ) :
    ADMM.FiniteMemory.graphPosition b (x + y) d =
      ADMM.FiniteMemory.graphPosition b x d + ADMM.FiniteMemory.graphPosition b y d := by
  cases b <;> simp [ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual,
    Pi.add_apply] <;> ring

/-- For any rational parameter, block, and history index, the graph normal is additive in the history. -/
theorem graphNormal_add {ℓ : ℕ} (γ : ℚ) (b : Block) (d : Fin (ℓ + 1))
    (x y : (Fin (ℓ + 2) × Fin 2) → ℚ) :
    graphNormal γ b (x + y) d = graphNormal γ b x d + graphNormal γ b y d := by
  cases b <;> simp [graphNormal, ADMM.FiniteMemory.graphPosition,
    ADMM.FiniteMemory.residual, Pi.add_apply] <;> ring

/-- A graph normal times a graph position at independently chosen sites polarizes to a symmetric product entry. -/
theorem polar_graph {ℓ : ℕ} (γ : ℚ) (b : Block) (a d : Fin (ℓ + 1))
    (i j : Fin (ℓ + 2) × Fin 2) :
    matrixOfQuadratic (fun Z ↦ graphNormal γ b Z a *
      ADMM.FiniteMemory.graphPosition b Z d) i j =
    productEntry (fun Z ↦ graphNormal γ b Z a)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d) i j :=
  polar_mul _ _ (graphNormal_add γ b a) (graphPosition_add b d) i j

/-- A graph normal times an oriented difference of graph positions polarizes to a symmetric product entry. -/
theorem polar_graph_diff {ℓ : ℕ} (γ : ℚ) (b : Block) (n a d : Fin (ℓ + 1))
    (i j : Fin (ℓ + 2) × Fin 2) :
    matrixOfQuadratic (fun Z ↦ graphNormal γ b Z n *
      (ADMM.FiniteMemory.graphPosition b Z a - ADMM.FiniteMemory.graphPosition b Z d)) i j =
    productEntry (fun Z ↦ graphNormal γ b Z n)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z a -
        ADMM.FiniteMemory.graphPosition b Z d) i j := by
  apply polar_mul _ _ (graphNormal_add γ b n) _ i j
  intro x y
  rw [graphPosition_add, graphPosition_add]
  ring

/-- The squared residual at a given history index polarizes to the symmetric product entry of the residual with itself. -/
theorem polar_residual {ℓ : ℕ} (d : Fin (ℓ + 1)) (i j : Fin (ℓ + 2) × Fin 2) :
    matrixOfQuadratic (fun Z ↦ ADMM.FiniteMemory.residual Z d *
      ADMM.FiniteMemory.residual Z d) i j =
    productEntry (fun Z ↦ ADMM.FiniteMemory.residual Z d)
      (fun Z ↦ ADMM.FiniteMemory.residual Z d) i j := by
  apply polar_mul <;> intro x y <;> simp [ADMM.FiniteMemory.residual, Pi.add_apply] <;> ring

/-- Sparse coordinate expression for the supply matrix before storage completion. -/
def supplyEntry {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i j : Fin (ℓ + 2) × Fin 2) : ℚ :=
  c.omega *
    (productEntry (fun Z ↦ graphNormal γ .F Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition .F Z 0) i j +
      productEntry (fun Z ↦ graphNormal γ .J Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition .J Z 0) i j) +
    c.epsilon * productEntry (fun Z ↦ ADMM.FiniteMemory.residual Z 0)
      (fun Z ↦ ADMM.FiniteMemory.residual Z 0) i j +
    ∑ b : Block, ∑ d : Fin ℓ,
      (lagMinusValue c b d * productEntry (fun Z ↦ graphNormal γ b Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z 0 -
          ADMM.FiniteMemory.graphPosition b Z d.succ) i j +
       lagPlusValue c b d * productEntry (fun Z ↦ graphNormal γ b Z d.succ)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d.succ -
          ADMM.FiniteMemory.graphPosition b Z 0) i j)

/-- The supply matrix entry is the weighted sum of the graph, residual, and directed lag
entries, so it can be evaluated without three evaluations of the full supply. -/
theorem supplyMatrix_factored {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i j : Fin (ℓ + 2) × Fin 2) : supplyMatrix c γ i j = supplyEntry c γ i j := by
  unfold supplyMatrix supply
  simp_rw [pow_two, mul_assoc, polar_add, polar_sum, polar_smul]
  simp only [polar_add, polar_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, polar_graph, polar_graph_diff, polar_residual, supplyEntry]

end

/-- Constant history in one of the two scalar coordinates. -/
def constantVector {k : ℕ} (a : Fin 2) : (Fin k × Fin 2) → ℚ :=
  fun i ↦ constantModes k i a

/-- The Kronecker entries sum to the corresponding constant history. -/
theorem sum_unitVector {k : ℕ} (a : Fin 2) (i : Fin k × Fin 2) :
    (∑ t : Fin k, unitVector (t, a) i) = constantVector a i := by
  rcases i with ⟨i, q⟩
  by_cases h : q = a <;> simp [unitVector, constantVector, constantModes_apply, Prod.mk.injEq, h]

/-- Summing graph positions on the coordinate vectors at mode `a` gives the graph position on
the corresponding constant history. -/
theorem sum_graphPosition {ℓ : ℕ} (b : Block) (d : Fin (ℓ + 1)) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), ADMM.FiniteMemory.graphPosition b (unitVector (t, a)) d) =
      ADMM.FiniteMemory.graphPosition b (constantVector a) d := by
  cases b <;>
    simp only [ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_unitVector]

/-- For a rational parameter `γ`, summing graph normals on the coordinate vectors at mode `a`
gives the graph normal on the corresponding constant history. -/
theorem sum_graphNormal {ℓ : ℕ} (γ : ℚ) (b : Block) (d : Fin (ℓ + 1)) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), graphNormal γ b (unitVector (t, a)) d) =
      graphNormal γ b (constantVector a) d := by
  cases b <;>
    simp only [graphNormal, ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_unitVector]

/-- A symmetric bilinear entry against one constant history. -/
def actionProduct {k : ℕ} (f g : ((Fin k × Fin 2) → ℚ) → ℚ)
    (i : Fin k × Fin 2) (a : Fin 2) : ℚ :=
  (f (unitVector i) * g (constantVector a) +
    f (constantVector a) * g (unitVector i)) / 2

/-- If both functions send the sum of the mode's coordinate vectors to the sum of their
evaluations, the symmetric product entries sum to the action entry. -/
theorem sum_productEntry {k : ℕ} (f g : ((Fin k × Fin 2) → ℚ) → ℚ)
    (i : Fin k × Fin 2) (a : Fin 2)
    (hf : (∑ t : Fin k, f (unitVector (t, a))) = f (constantVector a))
    (hg : (∑ t : Fin k, g (unitVector (t, a))) = g (constantVector a)) :
    (∑ t : Fin k, productEntry f g i (t, a)) = actionProduct f g i a := by
  simp only [productEntry, actionProduct, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hf, hg]

/-- The sum of coordinate-vector evaluations of an oriented graph position difference is its
evaluation on the constant history. -/
theorem sum_graphPosition_diff {ℓ : ℕ} (b : Block) (d e : Fin (ℓ + 1)) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), (ADMM.FiniteMemory.graphPosition b (unitVector (t, a)) d -
      ADMM.FiniteMemory.graphPosition b (unitVector (t, a)) e)) =
    ADMM.FiniteMemory.graphPosition b (constantVector a) d -
      ADMM.FiniteMemory.graphPosition b (constantVector a) e := by
  rw [Finset.sum_sub_distrib, sum_graphPosition, sum_graphPosition]

/-- Summing the adjacent-sample residual on the coordinate vectors at mode `a` gives the
residual on the corresponding constant history. -/
theorem sum_residual {ℓ : ℕ} (d : Fin (ℓ + 1)) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), ADMM.FiniteMemory.residual (unitVector (t, a)) d) =
      ADMM.FiniteMemory.residual (constantVector a) d := by
  simp only [ADMM.FiniteMemory.residual, Finset.sum_sub_distrib, sum_unitVector]

/-- The symmetric product of a graph normal and a graph position at independently chosen sites
sums to its action on the constant mode. -/
theorem sum_product_graph {ℓ : ℕ} (γ : ℚ) (b : Block) (n d : Fin (ℓ + 1))
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), productEntry (fun Z ↦ graphNormal γ b Z n)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d) i (t, a)) =
    actionProduct (fun Z ↦ graphNormal γ b Z n)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d) i a :=
  sum_productEntry _ _ i a (sum_graphNormal γ b n a) (sum_graphPosition b d a)

/-- The symmetric product of a graph normal and an oriented position difference sums to its
action on the constant mode. -/
theorem sum_product_graph_diff {ℓ : ℕ} (γ : ℚ) (b : Block) (n d e : Fin (ℓ + 1))
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), productEntry (fun Z ↦ graphNormal γ b Z n)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d -
        ADMM.FiniteMemory.graphPosition b Z e) i (t, a)) =
    actionProduct (fun Z ↦ graphNormal γ b Z n)
      (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d -
        ADMM.FiniteMemory.graphPosition b Z e) i a :=
  sum_productEntry _ _ i a (sum_graphNormal γ b n a) (sum_graphPosition_diff b d e a)

/-- The entries of the squared-residual term sum to its action on the constant mode. -/
theorem sum_product_residual {ℓ : ℕ} (d : Fin (ℓ + 1))
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), productEntry (fun Z ↦ ADMM.FiniteMemory.residual Z d)
      (fun Z ↦ ADMM.FiniteMemory.residual Z d) i (t, a)) =
    actionProduct (fun Z ↦ ADMM.FiniteMemory.residual Z d)
      (fun Z ↦ ADMM.FiniteMemory.residual Z d) i a :=
  sum_productEntry _ _ i a (sum_residual d a) (sum_residual d a)

/-- Direct action of the supply matrix on constant modes, without constructing Q. -/
def supplyActionEntry {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) : ℚ :=
  c.omega *
    (actionProduct (fun Z ↦ graphNormal γ .F Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition .F Z 0) i a +
      actionProduct (fun Z ↦ graphNormal γ .J Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition .J Z 0) i a) +
    c.epsilon * actionProduct (fun Z ↦ ADMM.FiniteMemory.residual Z 0)
      (fun Z ↦ ADMM.FiniteMemory.residual Z 0) i a +
    ∑ b : Block, ∑ d : Fin ℓ,
      (lagMinusValue c b d * actionProduct (fun Z ↦ graphNormal γ b Z 0)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z 0 -
          ADMM.FiniteMemory.graphPosition b Z d.succ) i a +
       lagPlusValue c b d * actionProduct (fun Z ↦ graphNormal γ b Z d.succ)
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z d.succ -
          ADMM.FiniteMemory.graphPosition b Z 0) i a)

private theorem sum_swap {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (f : α → β → δ → ℚ) : (∑ a, ∑ b, ∑ d, f a b d) = ∑ b, ∑ d, ∑ a, f a b d := by
  rw [Finset.sum_comm]
  congr 1
  ext b
  rw [Finset.sum_comm]

/-- The weighted sum of graph normal and position-difference product entries acts on a constant
mode term by term, with arbitrary block weights and site maps. -/
theorem sum_weighted_graph_diff {ℓ : ℕ} (γ : ℚ)
    (v : Block → Fin ℓ → ℚ) (n d e : Fin ℓ → Fin (ℓ + 1))
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) :
    (∑ t : Fin (ℓ + 2), ∑ b : Block, ∑ r : Fin ℓ,
      v b r * productEntry (fun Z ↦ graphNormal γ b Z (n r))
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z (d r) -
          ADMM.FiniteMemory.graphPosition b Z (e r)) i (t, a)) =
    ∑ b : Block, ∑ r : Fin ℓ,
      v b r * actionProduct (fun Z ↦ graphNormal γ b Z (n r))
        (fun Z ↦ ADMM.FiniteMemory.graphPosition b Z (d r) -
          ADMM.FiniteMemory.graphPosition b Z (e r)) i a := by
  rw [sum_swap]
  simp only [← Finset.mul_sum, sum_product_graph_diff]

/-- Each entry of the supply matrix acting on the constant modes is the direct rational sum of
graph, residual, and directed lag contributions. -/
theorem supplyConstantModes_factored {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i : Fin (ℓ + 2) × Fin 2) (a : Fin 2) :
    supplyConstantModes c γ i a = supplyActionEntry c γ i a := by
  rw [supplyConstantModes, mul_constantModes]
  simp_rw [supplyMatrix_factored]
  unfold supplyEntry supplyActionEntry
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sum_weighted_graph_diff, sum_product_graph, sum_product_residual]

/-- The first constant mode only sees the nearest eta difference. -/
theorem supplyConstantModes_zero {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i : Fin (ℓ + 2) × Fin 2) :
    supplyConstantModes c γ i 0 =
      c.omega / 2 * (unitVector i (1, 0) - unitVector i (0, 0)) := by
  rw [supplyConstantModes_factored]
  simp [supplyActionEntry, sum_block, actionProduct, constantVector, constantModes,
    graphNormal, ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  ring

/-- Directed lag sign for the second constant mode. -/
def actionLag {ℓ : ℕ} (c : RationalCase ℓ) (b : Block) (d : Fin ℓ) : ℚ :=
  match b with
  | .F => lagPlusValue c b d - lagMinusValue c b d
  | .J => lagMinusValue c b d - lagPlusValue c b d

/-- The second constant mode gives the negative newest residual weighted by `c.omega` and the
signed lag-weighted position differences, all scaled by `γ / 2`. Position differences
evaluated on the constant history vanish. -/
theorem supplyConstantModes_one {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i : Fin (ℓ + 2) × Fin 2) :
    supplyConstantModes c γ i 1 = γ / 2 *
      (-c.omega * ADMM.FiniteMemory.residual (unitVector i) 0 +
        ∑ b : Block, ∑ d : Fin ℓ, actionLag c b d *
          (ADMM.FiniteMemory.graphPosition b (unitVector i) 0 -
            ADMM.FiniteMemory.graphPosition b (unitVector i) d.succ)) := by
  rw [supplyConstantModes_factored]
  simp only [supplyActionEntry, sum_block]
  simp only [actionProduct, constantVector, constantModes, graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual, ↓reduceIte, sub_self,
    mul_zero, zero_sub, zero_add, add_zero, mul_one, zero_mul, zero_div, Fin.isValue,
    zero_ne_one, actionLag]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · congr 1 <;> apply Finset.sum_congr rfl <;> intro d hd <;> ring

/-- Rational polarization is symmetric, so only one triangle needs evaluation. -/
theorem supplyMatrix_comm {ℓ : ℕ} (c : RationalCase ℓ) (γ : ℚ)
    (i j : Fin (ℓ + 2) × Fin 2) :
    supplyMatrix c γ i j = supplyMatrix c γ j i := by
  change (supply c γ (unitVector i + unitVector j) - supply c γ (unitVector i) -
    supply c γ (unitVector j)) / 2 =
    (supply c γ (unitVector j + unitVector i) - supply c γ (unitVector j) -
      supply c γ (unitVector i)) / 2
  rw [add_comm (unitVector i) (unitVector j)]
  ring

/-- Embed storage on the previous history, inserting a zero initial pair. -/
def previousPadding {k : ℕ} (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) :
    Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℚ := fun i j ↦
  Fin.cases 0 (fun a ↦ Fin.cases 0 (fun b ↦ P (a, i.2) (b, j.2)) j.1) i.1

/-- Embed storage on the current history, inserting a zero terminal pair. -/
def currentPadding {k : ℕ} (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) :
    Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℚ := fun i j ↦
  Fin.lastCases 0 (fun a ↦ Fin.lastCases 0 (fun b ↦ P (a, i.2) (b, j.2)) j.1) i.1

/-- Inserting a zero initial block realizes the previous-history contraction. -/
theorem quadratic_previousPadding {k : ℕ}
    (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (Z : (Fin (k + 1) × Fin 2) → ℚ) :
    quadraticStorage (previousPadding P) Z =
      quadraticStorage P (fun i ↦ Z (i.1.succ, i.2)) := by
  simp only [quadraticStorage, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp only [previousPadding, Fin.cases_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.cases_succ]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cases_succ]

/-- Inserting a zero final block realizes the current-history contraction. -/
theorem quadratic_currentPadding {k : ℕ}
    (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (Z : (Fin (k + 1) × Fin 2) → ℚ) :
    quadraticStorage (currentPadding P) Z =
      quadraticStorage P (fun i ↦ Z (i.1.castSucc, i.2)) := by
  simp only [quadraticStorage, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [currentPadding, Fin.lastCases_last, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.lastCases_castSucc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.lastCases_castSucc]

/-- Descent entries are sparse padded-storage entries minus the supply matrix. -/
theorem descentMatrix_factored {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (i j : Fin (ℓ + 2) × Fin 2) :
    descentMatrix c e i j =
      (previousPadding (storageMatrix c e) i j +
        previousPadding (storageMatrix c e) j i) / 2 -
      (currentPadding (storageMatrix c e) i j +
        currentPadding (storageMatrix c e) j i) / 2 -
      supplyMatrix c (endpointGamma c e) i j := by
  have hp := quadratic_previousPadding (storageMatrix c e)
  have hc := quadratic_currentPadding (storageMatrix c e)
  unfold descentMatrix
  simp_rw [← hp, ← hc, polar_sub]
  simp only [Matrix.sub_apply, polar_storage, supplyMatrix]

end ADMM.FiniteMemory.Reconstruction.MatrixAssembly
