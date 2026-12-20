/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Circulant blocks of a two-family Gram matrix

`Matrix.phaseBlock` fixes the family index of the row and column of a matrix
indexed by `Fin 2 × Fin N`. Invariance under a common cyclic shift of the
phase indices is equivalent to each of the four blocks being circulant. When
the phase set is nonempty, the column at phase zero generates each block.

For a positive semidefinite real matrix with at least two phases, symmetry
determines one mixed block as the transpose of the other, so three circulant
generators suffice.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen, *The multiplier step size in classical
  two-block ADMM: convergence and counterexamples*, Section 4.
-/

@[expose] public section

namespace Matrix

/-- The `(a,b)` phase block of a two-block Gram matrix. -/
def phaseBlock {N : ℕ} (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (a b : Fin 2) : Matrix (Fin N) (Fin N) ℝ :=
  G.submatrix (fun i ↦ (a, i)) (fun j ↦ (b, j))

/-- Entry formula for a block of a two-block Gram matrix. -/
theorem phaseBlock_apply {N : ℕ} (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (a b : Fin 2) (i j : Fin N) :
    phaseBlock G a b i j = G (a, i) (b, j) := by
  -- Evaluate the selected matrix block at its two phase indices.
  rfl

/-- Every two-block Gram entry depends only on the common cyclic phase difference. -/
def IsBlockCirculant {N : ℕ}
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ) : Prop :=
  ∀ (a b : Fin 2) (i j k l : Fin N), i - j = k - l →
    phaseBlock G a b i j = phaseBlock G a b k l

/-- Simultaneous cyclicity is common phase-difference invariance of every block. -/
theorem isBlockCirculant_iff {N : ℕ}
    {G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ} :
    IsBlockCirculant G ↔
      ∀ (a b : Fin 2) (i j k l : Fin N), i - j = k - l →
        phaseBlock G a b i j = phaseBlock G a b k l := by
  -- Expose the common phase-difference invariance condition.
  rfl

/-- Simultaneous cyclicity is equivalent to every Gram block being circulant.
In a nonempty phase type, its generator is the column at phase zero. -/
theorem isBlockCirculant_iff_circulant {N : ℕ}
    {G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ} :
    IsBlockCirculant G ↔
      ∀ a b : Fin 2, ∃ r : Fin N → ℝ, phaseBlock G a b = Matrix.circulant r := by
  -- Normalize each nonempty block by its column at phase zero.
  constructor
  · intro hcyclic a b
    cases N with
    | zero =>
        refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
        ext i
        exact Fin.elim0 i
    | succ n =>
        let r : Fin (n + 1) → ℝ := fun d ↦ phaseBlock G a b d 0
        refine ⟨r, ?_⟩
        ext i j
        rw [Matrix.circulant_apply]
        simpa only [r] using hcyclic a b i j (i - j) 0 (sub_zero (i - j)).symm
  · intro hblocks a b i j k l hdifference
    rcases hblocks a b with ⟨r, hr⟩
    rw [hr, Matrix.circulant_apply, Matrix.circulant_apply, hdifference]

/-- Simultaneous cyclic invariance gives three circulant Gram blocks, with the fourth
mixed block determined by positive semidefinite symmetry. -/
theorem circulantBlocks_of_posSemidef {N : ℕ} (hN : 2 ≤ N)
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (hG : G.PosSemidef) (hcyclic : IsBlockCirculant G) :
    ∃ r₀₀ r₀₁ r₁₁ : Fin N → ℝ,
      phaseBlock G 0 0 = Matrix.circulant r₀₀ ∧
        phaseBlock G 0 1 = Matrix.circulant r₀₁ ∧
          phaseBlock G 1 1 = Matrix.circulant r₁₁ ∧
            phaseBlock G 1 0 = (phaseBlock G 0 1).transpose := by
  -- Extract the three independent circulant rows from simultaneous cyclicity.
  have hblocks := isBlockCirculant_iff_circulant.mp hcyclic
  rcases hblocks 0 0 with ⟨r₀₀, hr₀₀⟩
  rcases hblocks 0 1 with ⟨r₀₁, hr₀₁⟩
  rcases hblocks 1 1 with ⟨r₁₁, hr₁₁⟩
  refine ⟨r₀₀, r₀₁, r₁₁, hr₀₀, hr₀₁, hr₁₁, ?_⟩
  -- Hermitian symmetry determines the remaining mixed block by transposition.
  ext i j
  rw [phaseBlock_apply, Matrix.transpose_apply, phaseBlock_apply]
  simpa only [star_trivial] using
    (hG.isHermitian.apply (1, i) (0, j)).symm

end Matrix
