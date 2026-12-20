/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# The period-48 block-circulant matrix

The integer matrix `integerMatrix` has two blocks of 48 phases. Its diagonal
blocks are symmetric circulants, and its off-diagonal blocks are transposes
of each other. The matrix `j0` gives the same entries with indices in `Fin 96`.

The real Gram matrix scales the integer matrix by two, subtracts the identity,
and adds a rank-one term from the alternating phase vector. The support
formulas for that alternating component distinguish odd and even cyclic
displacements and give the contribution against the origin.
-/

@[expose] public section

namespace ConsensusADMM
namespace Period48

universe u

/-- The period-48 circulant matrix whose `(i, j)` entry is `t (j - i)`. -/
def circulant {α : Type u} (t : Fin 48 → α) : Matrix (Fin 48) (Fin 48) α :=
  (Matrix.circulant t).transpose

/-- Entrywise evaluation of the period-48 circulant convention. -/
theorem circulant_apply {α : Type u} (t : Fin 48 → α) (i j : Fin 48) :
    circulant t i j = t (j - i) := by
  -- Transposition reverses Mathlib's native circulant index order.
  rfl

/-- The first explicit integer row of the period-48 block matrix. -/
def p : Fin 48 → ℤ :=
  ![37932, -3601, 27699, -4385, 9569, -3965, 1106, -2310,
    515, -1598, -1960, -2426, -4551, -3342, -2551, -4148,
    -1242, -6080, -3938, -8642, -1703, -9814, 9564, -9524,
    16733, -9524, 9564, -9814, -1703, -8642, -3938, -6080,
    -1242, -4148, -2551, -3342, -4551, -2426, -1960, -1598,
    515, -2310, 1106, -3965, 9569, -4385, 27699, -3601]

/-- The second explicit integer row of the period-48 block matrix. -/
def q : Fin 48 → ℤ :=
  ![2045401, 1165055, 1802561, 1039586, 1317523, 820868, 930843, 542553,
    616940, 226876, 223093, -101483, -158712, -413039, -396472, -688635,
    -591694, -920015, -824567, -1095956, -922689, -1205432, -794050,
    -1253193, -685312, -1253193, -794050, -1205432, -922689, -1095956,
    -824567, -920015, -591694, -688635, -396472, -413039, -158712,
    -101483, 223093, 226876, 616940, 542553, 930843, 820868, 1317523,
    1039586, 1802561, 1165055]

/-- The explicit off-diagonal integer row of the period-48 block matrix. -/
def c : Fin 48 → ℤ :=
  ![-21558, 127272, -2356, 45407, -31559, -36058, -80712, -75520,
    -102235, -91104, -104379, -102662, -113814, -97761, -116938,
    -73446, -97040, -50608, -79134, -28632, -80884, 16153, -68998,
    72263, -19755, 93154, 27907, 70734, 34675, 50022, 25229, 56179,
    36347, 65451, 52479, 61808, 47034, 62637, 35599, 74150, 34345,
    80071, 18943, 86439, -21207, 116423, -43291, 148934]

/-- The row `p` is invariant under negation at phases from 1 through 23. -/
theorem p_reflect (i : Fin 48) (one_le : 1 ≤ i.val) (le_twentyThree : i.val ≤ 23) :
    p (-i) = p i := by
  -- Enumerate the bounded phases and evaluate the displayed row at each phase.
  fin_cases i <;> decide

/-- The row `q` is invariant under negation at phases from 1 through 23. -/
theorem q_reflect (i : Fin 48) (one_le : 1 ≤ i.val) (le_twentyThree : i.val ≤ 23) :
    q (-i) = q i := by
  -- Enumerate the bounded phases and evaluate the displayed row at each phase.
  fin_cases i <;> decide

/-- The unscaled integer matrix on two blocks of 48 phases, with circulant rows
`p`, `q`, and `c`. -/
def integerMatrix : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℤ :=
  fun a b ↦
    if a.1 = 0 then
      if b.1 = 0 then circulant p a.2 b.2 else circulant c a.2 b.2
    else if b.1 = 0 then circulant c b.2 a.2 else circulant q a.2 b.2

/-- Entrywise block formula for the unscaled period-48 integer matrix. -/
theorem integerMatrix_apply (a b : Fin 2) (i j : Fin 48) :
    integerMatrix (a, i) (b, j) =
      if a = 0 then
        if b = 0 then circulant p i j else circulant c i j
      else if b = 0 then circulant c j i else circulant q i j := by
  -- Pair projections expose exactly the four block choices in the definition.
  rfl

/-- The unscaled period-48 integer matrix is symmetric. -/
theorem integerMatrix_transpose : integerMatrix.transpose = integerMatrix := by
  -- First certify negation invariance for every phase of the two diagonal rows.
  have hp : ∀ k : Fin 48, p (-k) = p k := by
    intro k
    fin_cases k <;> decide
  have hq : ∀ k : Fin 48, q (-k) = q k := by
    intro k
    fin_cases k <;> decide
  -- Entrywise extensionality leaves the four block positions; the off-diagonal
  -- pair agrees definitionally, and negation invariance closes each diagonal.
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · have hs : (Matrix.circulant p).IsSymm := Matrix.Fin.circulant_isSymm_iff.mpr hp
    simpa [Matrix.transpose_apply, integerMatrix_apply, circulant] using
      Matrix.IsSymm.ext_iff.mp hs j i
  · simp [Matrix.transpose_apply, integerMatrix_apply]
  · simp [Matrix.transpose_apply, integerMatrix_apply]
  · have hs : (Matrix.circulant q).IsSymm := Matrix.Fin.circulant_isSymm_iff.mpr hq
    simpa [Matrix.transpose_apply, integerMatrix_apply, circulant] using
      Matrix.IsSymm.ext_iff.mp hs j i

/-- The integer matrix `2K - I₉₆` on the flat scalar coordinates of `Fin 96`,
where `K` is the period-48 two-block integer matrix. -/
def j0 : Matrix (Fin 96) (Fin 96) ℤ := fun i j ↦
  2 * integerMatrix (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) -
    if i = j then 1 else 0

/-- Entrywise evaluation of the flat integer matrix `2K - I₉₆`. -/
theorem j0_apply (i j : Fin 96) :
    j0 i j =
      2 * integerMatrix (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) -
        if i = j then 1 else 0 := by
  -- The right-hand side is the defining body of `j0`, so evaluation is
  -- definitional: `j0` is a plain function on matrix entries.
  rfl

/-- Two-block evaluation of the flat integer matrix `2K - I₉₆` on `Fin 2 × Fin 48`
coordinates. -/
theorem j0_blocks (a b : Fin 2) (i j : Fin 48) :
    j0 (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      2 * integerMatrix (a, i) (b, j) -
        (if (a, i) = (b, j) then 1 else 0) := by
  -- Evaluate `j0` at the flat index and then normalize the composite index
  -- `finProdFinEquiv.symm (finProdFinEquiv _)` back to the block coordinates;
  -- the index equivalence also transports the diagonal `if` condition.
  rw [j0_apply]
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

/-- Entrywise commutativity of the unscaled period-48 integer matrix. -/
theorem integerMatrix_apply_comm (a b : Fin 2 × Fin 48) :
    integerMatrix a b = integerMatrix b a := by
  -- The transpose equality is definitionally the symmetry predicate, whose
  -- `apply` companion is exactly the entrywise commutation we need.
  exact Matrix.IsSymm.apply (show integerMatrix.IsSymm from integerMatrix_transpose) b a

/-- The integer matrix `2K - I₉₆` is symmetric. -/
theorem j0_isSymm : j0.IsSymm := by
  -- Reduction to entries: it suffices to compare `j0 j i` with `j0 i j`.
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  -- Unfold both entries; the `integerMatrix` factor is commuted by symmetry of
  -- `integerMatrix`, leaving only the two diagonal `if` conditions.
  simp only [j0]
  rw [integerMatrix_apply_comm (finProdFinEquiv.symm j) (finProdFinEquiv.symm i)]
  -- The conditions `j = i` and `i = j` agree, by cases on `i = j`.
  by_cases h : i = j
  · rw [h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

noncomputable section

/-- The multiplier value `γ₀ = 1887 / 1000` of the period-48 configuration. -/
def gammaZero : ℝ :=
  (1887 : ℝ) / 1000

/-- The multiplier `γ₀` equals the rational `1887 / 1000`. -/
theorem gammaZero_eq : gammaZero = (1887 : ℝ) / 1000 :=
  -- Definitional: the right-hand side is the defining body of `gammaZero`.
  rfl

/-- The alternating-component scale `σ = 6887062879763 / 6697811464000`. -/
def sigma : ℝ :=
  (6887062879763 : ℝ) / 6697811464000

/-- The scale `σ` equals the rational `6887062879763 / 6697811464000`. -/
theorem sigma_eq : sigma = (6887062879763 : ℝ) / 6697811464000 :=
  -- Definitional: the right-hand side is the defining body of `sigma`.
  rfl

/-- The period-48 alternating vector with coordinates `vᵢ = (-1) ^ i.val`. -/
def alternating (i : Fin 48) : ℝ :=
  (-1 : ℝ) ^ i.val

/-- Pointwise evaluation of the alternating period-48 vector. -/
theorem alternating_apply (i : Fin 48) : alternating i = (-1 : ℝ) ^ i.val :=
  -- Definitional: the right-hand side is the defining body of `alternating`.
  rfl

/-- Every coordinate of the alternating vector is a unit: `vᵢ * vᵢ = 1`. -/
lemma alternating_mul_self (i : Fin 48) : alternating i * alternating i = 1 := by
  -- Combine the two factors into a single power with an even exponent.
  simp only [alternating]
  rw [← pow_add]
  exact (Even.add_self i.val).neg_one_pow

/-- The alternating vector obeys the one-step relation `vᵢ₋₁ = -vᵢ`. -/
lemma alternating_sub_one_eq_neg (i : Fin 48) : alternating (i - 1) = -alternating i := by
  -- Consecutive phases have exponents of opposite parity, so their product is `-1`.
  have hodd : Odd ((i - 1).val + i.val) := by
    rw [Nat.odd_iff]
    fin_cases i <;> decide
  have hsum : alternating (i - 1) * alternating i = -1 := by
    simp only [alternating]
    rw [← pow_add]
    exact hodd.neg_one_pow
  rw [← mul_one (alternating (i - 1)), ← alternating_mul_self i, ← mul_assoc, hsum,
    neg_one_mul]

/-- A cyclic displacement in `Fin 48` has the same parity as the sum of the two phases. -/
lemma val_sub_mod_two (i j : Fin 48) : (j - i).val % 2 = (i.val + j.val) % 2 := by
  -- Descend from the cyclic remainder modulo `48` to the remainder modulo `2`.
  rw [Fin.val_sub, Nat.mod_mod_of_dvd _ (show 2 ∣ 48 by norm_num)]
  have hi : i.val < 48 := i.isLt
  have hj : j.val < 48 := j.isLt
  omega

/-- The alternating vector flips sign at odd cyclic displacement. -/
lemma alternating_eq_neg_of_odd_sub {i j : Fin 48} (h : Odd ((j - i).val)) :
    alternating j = -alternating i := by
  -- Transport the oddness hypothesis to the sum of the two phases.
  have hodd : Odd (i.val + j.val) := by
    rw [Nat.odd_iff] at h ⊢
    rw [← val_sub_mod_two i j]
    exact h
  have hsum : alternating j * alternating i = -1 := by
    simp only [alternating]
    rw [← pow_add, Nat.add_comm j.val i.val]
    exact hodd.neg_one_pow
  rw [← mul_one (alternating j), ← alternating_mul_self i, ← mul_assoc, hsum, neg_one_mul]

/-- The alternating vector is invariant at even cyclic displacement. -/
lemma alternating_eq_of_even_sub {i j : Fin 48} (h : Even ((j - i).val)) :
    alternating j = alternating i := by
  -- Transport the evenness hypothesis to the sum of the two phases.
  have heven : Even (i.val + j.val) := by
    rw [Nat.even_iff] at h ⊢
    rw [← val_sub_mod_two i j]
    exact h
  have hsum : alternating j * alternating i = 1 := by
    simp only [alternating]
    rw [← pow_add, Nat.add_comm j.val i.val]
    exact heven.neg_one_pow
  rw [← mul_one (alternating j), ← alternating_mul_self i, ← mul_assoc, hsum, one_mul]

/-- Every coordinate of the alternating vector equals `1` or `-1`. -/
lemma alternating_eq_one_or_eq_neg_one (i : Fin 48) : alternating i = 1 ∨ alternating i = -1 := by
  simpa only [alternating] using neg_one_pow_eq_or ℝ i.val

/-- The two-block vector `h = (-σ v, γ₀ v)`. -/
def perturbationVector (a : Fin 2 × Fin 48) : ℝ :=
  if a.1 = 0 then -sigma * alternating a.2 else gammaZero * alternating a.2

/-- Pointwise evaluation of the two blocks of `h`. -/
theorem perturbationVector_apply (b : Fin 2) (i : Fin 48) :
    perturbationVector (b, i) =
      if b = 0 then -sigma * alternating i else gammaZero * alternating i :=
  -- Definitional: the first block is read off by the projection `(b, i).1`.
  rfl

/-- The Gram matrix `H = 2K - I₉₆ + 3hhᵀ` in two-block coordinates, where `K`
is the period-48 integer block-circulant matrix. -/
def gramMatrix : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ :=
  fun a b ↦
    2 * (integerMatrix a b : ℝ) - (if a = b then 1 else 0) +
      3 * perturbationVector a * perturbationVector b

/-- Entrywise formula for the period-48 Gram matrix. -/
theorem gramMatrix_apply (a b : Fin 2 × Fin 48) :
    gramMatrix a b =
      2 * (integerMatrix a b : ℝ) - (if a = b then 1 else 0) +
        3 * perturbationVector a * perturbationVector b :=
  -- Definitional: the right-hand side is the defining body of `gramMatrix`.
  rfl

/-- The period-48 Gram matrix is symmetric. -/
theorem gramMatrix_isSymm : gramMatrix.IsSymm := by
  -- Reduce to the entrywise identity `H b a = H a b`.
  refine Matrix.IsSymm.ext fun a b => ?_
  by_cases hab : a = b
  · rw [hab]
  · -- Off the diagonal the integer block is symmetric and the rank-one term commutes.
    have hba : ¬ b = a := fun h => hab h.symm
    have hcomm : integerMatrix b a = integerMatrix a b :=
      Matrix.IsSymm.apply integerMatrix_transpose a b
    simp only [gramMatrix, ite_eq_right hab, ite_eq_right hba, hcomm]
    ring

/-- The alternating auxiliary `ηᵢ = -σ vᵢ`. -/
def alternatingEta (i : Fin 48) : ℝ :=
  -sigma * alternating i

/-- The auxiliary `ηᵢ` in terms of `σ` and the alternating vector. -/
theorem alternatingEta_apply (i : Fin 48) :
    alternatingEta i = -sigma * alternating i :=
  -- Definitional: the right-hand side is the defining body of `alternatingEta`.
  rfl

/-- The first difference `ρᵢ = vᵢ - vᵢ₋₁` of the alternating vector. -/
def alternatingResidual (i : Fin 48) : ℝ :=
  alternating i - alternating (i - 1)

/-- The first difference `ρᵢ` in terms of the alternating vector. -/
theorem alternatingResidual_apply (i : Fin 48) :
    alternatingResidual i = alternating i - alternating (i - 1) :=
  -- Definitional: the right-hand side is the defining body of `alternatingResidual`.
  rfl

/-- The combined alternating vertex `ξᵢ = ηᵢ + ρᵢ`. -/
def alternatingVertex (i : Fin 48) : ℝ :=
  alternatingEta i + alternatingResidual i

/-- The alternating vertex `ξᵢ` in terms of `η` and `ρ`. -/
theorem alternatingVertex_apply (i : Fin 48) :
    alternatingVertex i = alternatingEta i + alternatingResidual i :=
  -- Definitional: the right-hand side is the defining body of `alternatingVertex`.
  rfl

/-- The first-block support normal `aᵢ(γ) = ηᵢ₋₁ - γ * vᵢ₋₁ - ξᵢ`. -/
def alternatingFirstNormal (gamma : ℝ) (i : Fin 48) : ℝ :=
  alternatingEta (i - 1) - gamma * alternating (i - 1) - alternatingVertex i

/-- The first-block support normal `aᵢ(γ)` in terms of `η`, the alternating
vector, and the vertex `ξ`. -/
theorem alternatingFirstNormal_apply (gamma : ℝ) (i : Fin 48) :
    alternatingFirstNormal gamma i =
      alternatingEta (i - 1) - gamma * alternating (i - 1) - alternatingVertex i :=
  -- Definitional: the right-hand side is the defining body of `alternatingFirstNormal`.
  rfl

/-- The second-block support normal `cᵢ(γ) = γ * vᵢ₋₁ + ρᵢ`. -/
def alternatingSecondNormal (gamma : ℝ) (i : Fin 48) : ℝ :=
  gamma * alternating (i - 1) + alternatingResidual i

/-- The second-block support normal `cᵢ(γ)` in terms of the alternating vector
and the residual `ρ`. -/
theorem alternatingSecondNormal_apply (gamma : ℝ) (i : Fin 48) :
    alternatingSecondNormal gamma i =
      gamma * alternating (i - 1) + alternatingResidual i :=
  -- Definitional: the right-hand side is the defining body of `alternatingSecondNormal`.
  rfl

/-- The pair of first- and second-block support contributions of the alternating
component at phases `i` and `j`. -/
def alternatingSupport (gamma : ℝ) (i j : Fin 48) : ℝ × ℝ :=
  (alternatingFirstNormal gamma i *
      (alternatingVertex i - alternatingVertex j),
    alternatingSecondNormal gamma i * (alternatingEta i - alternatingEta j))

/-- At odd cyclic displacement the alternating component contributes the pair
`(2 * (2 - sigma) * (gamma + 2 * sigma - 2), 2 * sigma * (gamma - 2))` to the two
block supports. -/
theorem alternatingSupport_odd (gamma : ℝ) (i j : Fin 48)
    (odd : Odd ((j - i).val)) :
    alternatingSupport gamma i j =
      (2 * (2 - sigma) * (gamma + 2 * sigma - 2), 2 * sigma * (gamma - 2)) := by
  -- Unfold the support pair and normalize every occurrence of `vᵢ` and `vᵢ₋₁`.
  have hji : alternating j = -alternating i := alternating_eq_neg_of_odd_sub odd
  simp only [alternatingSupport, alternatingFirstNormal, alternatingSecondNormal,
    alternatingVertex, alternatingEta, alternatingResidual,
    alternating_sub_one_eq_neg i, alternating_sub_one_eq_neg j, hji]
  -- The remaining expression is a polynomial in `vᵢ`, and `vᵢ = ±1`.
  rcases alternating_eq_one_or_eq_neg_one i with h | h <;> rw [h] <;> ext <;> ring_nf

/-- At even cyclic displacement the alternating component contributes zero to
both non-origin supports. -/
theorem alternatingSupport_even (gamma : ℝ) (i j : Fin 48)
    (even : Even ((j - i).val)) :
    alternatingSupport gamma i j = (0, 0) := by
  -- Unfold the support pair; at even displacement both vertex and multiplier agree.
  have hji : alternating j = alternating i := alternating_eq_of_even_sub even
  simp only [alternatingSupport, alternatingFirstNormal, alternatingSecondNormal,
    alternatingVertex, alternatingEta, alternatingResidual,
    alternating_sub_one_eq_neg i, alternating_sub_one_eq_neg j, hji]
  ext <;> ring_nf

/-- The pair of alternating-component support contributions at phase `i`,
measured against the origin. -/
def alternatingOriginSupport (gamma : ℝ) (i : Fin 48) : ℝ × ℝ :=
  (alternatingFirstNormal gamma i * alternatingVertex i,
    alternatingSecondNormal gamma i * alternatingEta i)

/-- The origin contributions are half the two odd-displacement contributions. -/
theorem alternatingOriginSupport_eq (gamma : ℝ) (i : Fin 48) :
    alternatingOriginSupport gamma i =
      ((2 - sigma) * (gamma + 2 * sigma - 2), sigma * (gamma - 2)) := by
  -- Unfold the origin pair and normalize `vᵢ₋₁ = -vᵢ`.
  simp only [alternatingOriginSupport, alternatingFirstNormal, alternatingSecondNormal,
    alternatingVertex, alternatingEta, alternatingResidual, alternating_sub_one_eq_neg i]
  -- The remaining expression is a polynomial in `vᵢ`, and `vᵢ = ±1`.
  rcases alternating_eq_one_or_eq_neg_one i with h | h <;> rw [h] <;> ext <;> ring_nf

end

end Period48
end ConsensusADMM
