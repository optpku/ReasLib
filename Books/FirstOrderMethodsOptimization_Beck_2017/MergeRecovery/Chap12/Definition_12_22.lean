import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_13
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import ReasLib.MergeRecovery.PrivateAccess

section

open scoped BigOperators

noncomputable section

section

variable {m n : ℕ}

local notation "PixelIndex" => Fin m × Fin n
local notation "Mmn" => Matrix (Fin m) (Fin n) ℝ

namespace IsotropicTwoDimensionalTotalVariation

/-
Definition 12.22 is `source-facing`: it repartitions the isotropic two-dimensional total
variation into three sums indexed by residue classes of matrix diagonals.

Domain sampling against the nearby Chapter 12 owners gives:
- `source-facing`: the diagonal index sets `D_k`, the residue classes `K_i`, and the
  corresponding component family `ψ_i`;
- `core/canonical`: the existing regularizer `TV_I` from Definition 12.13 on
  `Matrix (Fin m) (Fin n) ℝ`;
- `bridge/view`: a decomposition of `TV_I` into three diagonal-indexed components.

The source does not define a new optimization problem or wrapper structure. The right public API
therefore keeps `TV_I` as the owner and adds the diagonal partition together with the component
functional that realizes the textbook `ψ_i`. -/

/- The diagonal offset `k = j - i` of a matrix index `(i, j)`, using zero-based indices on
`Fin m × Fin n`. -/
private def source0_diagonalOffset (ij : PixelIndex) : ℤ :=
  (ij.2 : ℤ) - ij.1

/- The set `D_k` of matrix indices lying on the diagonal with offset `k = j - i`. -/
end IsotropicTwoDimensionalTotalVariation

open IsotropicTwoDimensionalTotalVariation

local notation "D[" k "]" => D m n k
local notation "K[" i "]" => K m n i
local notation "ψ[" i "]" => isotropic_diagonal_component m n i

/- Semantic search note: `lean_leansearch` was unavailable in this runner, so the repair followed
the local Chapter 12 precedent for the ASCII owner plus source-facing `ψ[i]` notation surface. -/

/- Helper for Definition 12.22: evaluating the diagonal component `ψ_(i+1)` in the current
context expands it into the defining double sum over the residue-class block `K_(i+1)` and its
diagonals `D_k`. -/
end
