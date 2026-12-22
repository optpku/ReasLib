/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Convex.StandardSimplex
import Mathlib.LinearAlgebra.Matrix.Stochastic

import ReasLib.Probability.ReinforcementLearning.Data.Int.GCD
import ReasLib.LinearAlgebra.Matrix.MulVec

/-!
# Finite row-stochastic matrices

The right action of row-stochastic matrices on the ℓ¹ probability simplex gives
existence, uniqueness, and geometric mixing results for stationary distributions.
-/

open Finset NNReal WithLp Matrix PiLp Nat ContractingWith Metric Bornology Filter Function
open scoped BigOperators
open scoped Topology

namespace StochasticMatrix

universe u
variable {S : Type u} [Fintype S]
/-- The finite real ℓ¹ space on the index type `S`. -/
abbrev l1Space (S : Type u) := WithLp 1 (S → ℝ)

/-- The explicit coercion into finite real ℓ¹ used in the source development. -/
@[implicit_reducible] def instCoeForallRealL1Space : Coe (S → ℝ) (l1Space S) := ⟨WithLp.toLp 1⟩

/-- A probability vector has nonnegative coordinates with total sum one. -/
class StochasticVec (x : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ x s
  rowsum : ∑ s, x s = 1

/-- A real vector is stochastic exactly when it belongs to the standard simplex. -/
lemma stochasticVec_iff_mem_stdSimplex (x : S → ℝ) :
    StochasticVec x ↔ x ∈ standardSimplex ℝ S :=
  ⟨fun h => ⟨h.nonneg, h.rowsum⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Each coordinate of a probability vector is at most one. -/
lemma StochasticVec.le_one (x : S → ℝ) [StochasticVec x] (s : S) :
    x s ≤ 1 :=
  standardSimplex.le_one ⟨x, (stochasticVec_iff_mem_stdSimplex x).mp inferInstance⟩ s

section simplex

/-- The probability simplex of real vectors, equipped with the ambient ℓ¹ metric. -/
abbrev Simplex (S : Type u) [Fintype S] := {x : l1Space S | StochasticVec x.ofLp}

/-- The coordinates of an element of the ℓ¹ simplex form a probability vector. -/
instance instStochasticVecOfLpForallRealValL1SpaceMemSetSimplex (x : ↑(Simplex S)) : StochasticVec x.val.ofLp :=
  x.property

/-- The probability simplex is closed in the finite real ℓ¹ space. -/
instance instIsClosedL1SpaceSimplex : IsClosed (Simplex S) := by
  have h : Simplex S = WithLp.ofLp ⁻¹' standardSimplex ℝ S :=
    Set.ext fun x => stochasticVec_iff_mem_stdSimplex x.ofLp
  rw [h]
  exact (isClosed_standardSimplex ℝ S).preimage (PiLp.continuous_ofLp 1 _)

/-- The ℓ¹ probability simplex is complete with its inherited metric. -/
theorem instCompleteSpaceElemL1SpaceSimplex : CompleteSpace (Simplex S) :=
  IsClosed.completeSpace_coe

/-- The ℓ¹ norm of a finite real tuple is the sum of the absolute values of its entries. -/
lemma l1_norm_eq_sum (f : l1Space S) : ‖f‖ = ∑ s, |f s| := by
  simpa using PiLp.norm_eq_of_L1 f

/-- The ℓ¹ nonnegative norm of a probability vector is one. -/
lemma l1_norm_eq_one (x : S → ℝ) [StochasticVec x] :
    ‖WithLp.toLp 1 x‖₊ = 1 := by
  rw [PiLp.nnnorm_eq_of_L1]
  apply NNReal.eq
  simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_one]
  rw [←StochasticVec.rowsum (x := x)]
  exact sum_congr rfl fun s _ => Real.norm_of_nonneg (StochasticVec.nonneg s)

/-- The probability simplex lies in the closed ℓ¹ unit ball about zero. -/
lemma simplex_subset_closedBall :
    Simplex S ⊆ closedBall (0 : l1Space S) 1 := by
  intro x hx
  have h := @l1_norm_eq_one S _ x.ofLp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (congrArg ((↑) : ℝ≥0 → ℝ) h).le

/-- The probability simplex is compact in the ℓ¹ topology. -/
lemma simples_is_compact : IsCompact (Simplex S) := by
  have h : Simplex S = WithLp.toLp 1 '' standardSimplex ℝ S := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, (stochasticVec_iff_mem_stdSimplex x.ofLp).mp hx, toLp_ofLp 1 x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (stochasticVec_iff_mem_stdSimplex y).mpr hy
  rw [h]
  exact (isCompact_standardSimplex ℝ S).image (PiLp.continuous_toLp 1 _)

end simplex

/-- A square matrix is row stochastic when every row is a probability vector. -/
class RowStochastic (P : Matrix S S ℝ) : Prop where
  stochastic : ∀ s, StochasticVec (P s)

/-- A real matrix is row stochastic exactly when it lies in the row-stochastic submonoid. -/
lemma rowStochastic_iff_mem_rowStochastic [DecidableEq S] (P : Matrix S S ℝ) :
    RowStochastic P ↔ P ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun h => ⟨fun i => (h.stochastic i).nonneg, fun i => (h.stochastic i).rowsum⟩,
    fun h => ⟨fun i => ⟨h.1 i, h.2 i⟩⟩⟩

/-- Weighting the rows of a stochastic matrix by a probability vector gives total mass one. -/
lemma sum_svec_mul_smat_eq_one
  (μ : S → ℝ) [StochasticVec μ] (P : Matrix S S ℝ) [RowStochastic P]
  : ∑ i, ∑ j, μ i * P i j = 1 := by
  have hμ := (inferInstance : StochasticVec μ)
  have hP := (inferInstance : RowStochastic P).stochastic
  rw [sum_congr rfl]
  rotate_left
  intro i hi
  apply Eq.trans
  rw [←mul_sum]
  simp [(hP i).rowsum]
  rfl
  simp [hμ.rowsum]

/-- Right multiplication by a row-stochastic matrix preserves probability vectors. -/
instance svec_mul_smat_is_svec
  (μ : S → ℝ) [StochasticVec μ] (P : Matrix S S ℝ) [RowStochastic P]:
  StochasticVec (μ ᵥ* P) := by
  have hμ := (inferInstance : StochasticVec μ)
  have hP := (inferInstance : RowStochastic P).stochastic
  constructor
  case nonneg =>
    intro j
    have : 0 ≤ ∑ i, μ i * P i j := by
      refine sum_nonneg ?_
      intro i _
      exact mul_nonneg (hμ.nonneg i) ((hP i).nonneg j)
    simpa [Matrix.vecMul, dotProduct] using this
  case rowsum =>
    simp [vecMul]
    simp [dotProduct]
    rw [sum_comm]
    apply sum_svec_mul_smat_eq_one

/-- The product of two row-stochastic matrices is row stochastic. -/
instance smat_mul_smat_is_smat
    (P Q : Matrix S S ℝ) [RowStochastic P] [RowStochastic Q] :
    RowStochastic (P * Q) := by
  classical
  exact (rowStochastic_iff_mem_rowStochastic (P * Q)).mpr
    ((Matrix.rowStochastic ℝ S).mul_mem
      ((rowStochastic_iff_mem_rowStochastic P).mp inferInstance)
      ((rowStochastic_iff_mem_rowStochastic Q).mp inferInstance))

/-- Every natural power of a row-stochastic matrix is row stochastic. -/
instance smat_pow_is_smat [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] (n : ℕ) :
    RowStochastic (P ^ n) :=
  (rowStochastic_iff_mem_rowStochastic (P ^ n)).mpr
    ((Matrix.rowStochastic ℝ S).pow_mem
      ((rowStochastic_iff_mem_rowStochastic P).mp inferInstance) n)

/-- The transition weight over `m + n` steps bounds the weight through any given state at step `m`. -/
lemma chapman_kolmogorov_eq_ge [DecidableEq S]
  (P : Matrix S S ℝ) [RowStochastic P] (m n : ℕ) (i j : S) :
  ∀ k, (P ^ (m + n)) i j ≥ (P ^ m) i k * (P ^ n) k j := by
  have hP := (inferInstance : RowStochastic P).stochastic
  intro k
  rw [pow_add]
  simp [Matrix.mul_apply]
  rw [←sum_erase_add (a := k)]
  apply sub_nonneg.mp
  rw [add_sub_cancel_right]
  apply sum_nonneg
  intro l hl
  apply mul_nonneg
  · have hP := RowStochastic.stochastic (P := P ^ m)
    exact (hP i).nonneg l
  · have hP := RowStochastic.stochastic (P := P ^ n)
    exact (hP l).nonneg j
  · simp

section minorization

variable [DecidableEq S]

/-- A row-stochastic matrix is irreducible if every ordered pair of states has a positive transition
weight at some natural time. -/
class Irreducible (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  irreducible : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j

/-- The positive times at which the transition from `i` to itself has positive weight. -/
noncomputable def return_times (P : Matrix S S ℝ) [RowStochastic P] (i : S)
  : Set ℕ :=  {n : ℕ | 1 ≤ n ∧ 0 < (P ^ n) i i}

/-- Positive return times at a state are closed under addition. -/
instance instClosedUnderAddReturn_times (P : Matrix S S ℝ) [RowStochastic P] (i : S)
  : ClosedUnderAdd (return_times P i) := by
  constructor
  intro a b ha hb
  simp only [return_times, Set.mem_ofPred_eq] at ha hb ⊢
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · linarith
  · calc
      0 < (P ^ a) i i * (P ^ b) i i := by
        exact mul_pos ha2 hb2
    _ ≤ (P ^ (a + b)) i i := by
      exact (chapman_kolmogorov_eq_ge P a b i i i).le

/-- A row-stochastic matrix is aperiodic if each state's positive return times have a finite subset
with greatest common divisor one. -/
class Aperiodic (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  aperiodic : ∀ i, FiniteGCDOne (return_times P i)

/-- At each state of an aperiodic matrix, the positive return times have a finite gcd-one subset. -/
instance instFiniteGCDOneReturn_timesOfAperiodic (P : Matrix S S ℝ) [RowStochastic P] [Aperiodic P] (i : S)
  : FiniteGCDOne (return_times P i) := by
  exact (inferInstance : Aperiodic P).aperiodic i

/-- All sufficiently large powers of a finite irreducible aperiodic stochastic matrix have
strictly positive entries, with one threshold for all entries. -/
theorem eventually_positive [Nonempty S] (P : Matrix S S ℝ) [RowStochastic P]
  [Irreducible P] [Aperiodic P] :
  ∃ N, ∀ n i j, N ≤ n → 0 < (P ^ n) i j := by
  let h_exists_ni := fun i =>
    (Nat.all_but_finite_of_closed_under_add_and_gcd_one
      (A := (return_times P i)))
  let ni := fun i => (h_exists_ni i).choose
  have : ∃ N, ∀ n i, N ≤ n → 0 < (P ^ n) i i := by
    have : (Finset.univ (α := S)).Nonempty := by simp
    refine ⟨?N, ?hN⟩
    case N => exact sup' (Finset.univ (α := S)) this ni
    case hN =>
      intro n i hnge
      have hni : ni i ≤ n := by
        have : i ∈ Finset.univ (α := S) := by simp
        have := le_sup' ni this
        linarith
      have := (h_exists_ni i).choose_spec n hni
      simp [return_times] at this
      exact this.2
  obtain ⟨n₀, hn₀⟩ := this
  let h_exists_nij := fun ij : S × S =>
    (inferInstance : Irreducible P).irreducible ij.1 ij.2
  let nij := fun ij => (h_exists_nij ij).choose
  have : (Finset.univ (α := S × S)).Nonempty := by simp
  let n₁ := sup' (Finset.univ (α := S × S)) this nij
  refine ⟨?N, ?hN⟩
  case N => exact n₀ + n₁
  case hN =>
    intro n i j hnge
    let ij := nij (i, j)
    have : ij ≤ n₁ := by
      have : (i, j) ∈ Finset.univ (α := S × S) := by simp
      have := le_sup' nij this
      linarith
    have hnijn : ij ≤ n := by linarith
    have hn : n₀ ≤ n - ij := by
      rw [Nat.le_sub_iff_add_le hnijn]
      linarith
    have hPnij : 0 < (P ^ (ij)) i j := by
      simp [ij]; exact (h_exists_nij (i, j)).choose_spec
    have hPn₀ : 0 < (P ^ (n - ij)) j j := hn₀ (n - ij) j hn
    calc
      0
    _ < (P ^ (ij)) i j * (P ^ (n - ij)) j j := by
      exact mul_pos hPnij hPn₀
    _ ≤ (P ^ n) i j := by
      have hineq := chapman_kolmogorov_eq_ge P (ij) (n - ij) i j j
      have : ij + (n - ij) = n := by
        rw [add_comm, Nat.sub_add_cancel hnijn]
      rw [this] at hineq
      exact hineq.le

/-- Doeblin minorization requires every row to dominate the same probability vector scaled by
a constant strictly between zero and one. -/
class DoeblinMinorization (P : Matrix S S ℝ) [RowStochastic P] : Prop where
  minorize : ∃ (ε : ℝ) (ν : S → ℝ),
    0 < ε ∧ ε < 1 ∧ StochasticVec ν ∧ ∀ i j, P i j ≥ ε * ν j

/-- Some positive power of an irreducible aperiodic stochastic matrix satisfies Doeblin minorization. -/
theorem smat_minorizable_with_large_pow
  [Nonempty S] (P : Matrix S S ℝ)
  [RowStochastic P] [Irreducible P] [Aperiodic P] :
  ∃ N, 1 ≤ N ∧ DoeblinMinorization (P ^ N) := by
  obtain ⟨n₀, hn₀⟩ := eventually_positive P
  let n₁ := n₀ + 1
  have hn₀ := hn₀ n₁
  let hnij := fun ij : S × S => hn₀ ij.1 ij.2 (by unfold n₁; simp)
  have : (Finset.univ (α := S × S)).Nonempty := by simp
  let δij := fun ij : S × S => (P ^ n₁) ij.1 ij.2
  let δ := inf' (Finset.univ (α := S × S)) this δij
  have hδinf : ∀ ij, δ ≤ δij ij := by
    intro ij
    have : ij ∈ Finset.univ (α := S × S) := by simp
    have := inf'_le (f := δij) this
    exact this
  have hδrange : 0 < δ ∧ δ ≤ 1:= by
    obtain ⟨ij, hij, hijinf⟩ := exists_mem_eq_inf' this δij
    have hδdef : δ = δij ij := by unfold δ; simp [hijinf]
    have := hnij ij
    constructor
    case left => linarith
    case right =>
      obtain ⟨nonneg, rowsum⟩ := RowStochastic.stochastic (P := P ^ n₁) (ij.1)
      rw [hδdef, ←rowsum, ←sum_erase_add (a := ij.2) (h := by simp)]
      unfold δij
      apply sub_nonneg.mp
      rw [add_sub_cancel_right]
      apply sum_nonneg
      · intro j hj; exact nonneg j
  let δ' := δ * 1 / 2 * 1 / Fintype.card S
  refine ⟨n₁, ?hNpos, ?hN⟩
  case hNpos => unfold n₁; simp
  case hN =>
    constructor
    let ν : S → ℝ := fun j => 1 / Fintype.card S
    refine ⟨?ε, ?ν, ?hεpos, ?hεlt1, ?hν, ?hP⟩
    case ε => exact δ' * Fintype.card S
    case hεlt1 => unfold δ'; simp; linarith
    case hεpos => unfold δ'; simp; linarith
    case ν => exact ν
    case hν =>
      constructor
      case nonneg => intro s; simp [ν]
      case rowsum =>
      simp [ν, Finset.sum_const, Finset.card_univ]
    case hP =>
      intro i j
      have := hδinf (i, j)
      simp [δij] at this
      simp [ν]
      unfold δ'
      have : δ * 1 / 2 * 1 / Fintype.card S ≤ δ := by
        simp
        rw [div_div]
        apply mul_le_of_le_one_right (ha := hδrange.1.le) _
        have : 0 < Fintype.card S := by
          apply Fintype.card_pos_iff.mpr inferInstance
        have : 1 ≤ 2 * Fintype.card S := by linarith [Nat.le_of_lt this]
        set z := (2 : ℝ) * Fintype.card S
        have h1lez : 1 ≤ z := by unfold z; exact_mod_cast this
        have hpos : 0 < z := by linarith
        apply (inv_le_comm₀ hpos (by simp)).mpr
        simp
        exact h1lez
      linarith

end minorization

section contraction

private def broadcast (ν : S → ℝ) : Matrix S S ℝ :=
  Matrix.of (fun _ s' => ν s')

private lemma vecMul_broadcast (v : S → ℝ) (ν : S → ℝ) [StochasticVec ν] :
    v ᵥ* broadcast ν = fun j => (∑ i, v i) * ν j := by
  classical
  funext j
  simp [broadcast, Matrix.vecMul, Finset.sum_mul, dotProduct]

/-- Right multiplication by a row-stochastic matrix is nonexpansive in ℓ¹ on all real vectors. -/
theorem smat_nonexpansive_in_l1 (Q : Matrix S S ℝ) [RowStochastic Q] :
    ∀ (x y : S → ℝ),
      ‖WithLp.toLp 1 (x ᵥ* Q - y ᵥ* Q)‖₊ ≤ ‖WithLp.toLp 1 (x - y)‖₊ := by
  intro x y
  have hQ := (inferInstance : RowStochastic Q).stochastic
  have hxy : x ᵥ* Q - y ᵥ* Q = fun j => ∑ i, (x i - y i) * Q i j := by
    funext j
    simp [Matrix.vecMul, sub_eq_add_neg, sub_eq_add_neg, sum_add_distrib, add_mul, dotProduct]
  have hnorm : ‖WithLp.toLp 1 (x ᵥ* Q - y ᵥ* Q)‖₊ = ∑ j, |∑ i, (x i - y i) * Q i j| := by
    change ‖toLp 1 (x ᵥ* Q - y ᵥ* Q)‖ = _
    rw [PiLp.norm_eq_of_L1]
    change (∑ j, |(x ᵥ* Q - y ᵥ* Q) j|) = _
    rw [hxy]
  have : ∑ j, |∑ i, (x i - y i) * Q i j| ≤ ‖WithLp.toLp 1 (x - y)‖₊ := by
    calc
      ∑ j, |∑ i, (x i - y i) * Q i j|
    _ ≤ ∑ j, ∑ i, |(x i - y i) * Q i j| := by
      apply sum_le_sum
      · intro j _; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |(x i - y i)| * Q i j := by
      apply sum_le_sum
      · intro j _; apply sum_le_sum;
        · intro i _; simp [abs_mul]; simp [abs_of_nonneg ((hQ i).nonneg j)]
    _ = ∑ i, |x i - y i| * (∑ j, Q i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp [mul_comm, sum_mul]
    _ = ∑ i, |x i - y i| := by
      apply sum_congr rfl
      · intro i _; simp [(hQ i).rowsum]
    _ = ‖WithLp.toLp 1 (x - y)‖₊ := by simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  refine (NNReal.coe_le_coe.mp ?_)
  linarith

/-- Right multiplication by any natural power of a row-stochastic matrix is nonexpansive in ℓ¹. -/
theorem smat_pow_nonexpansive_in_l1 [DecidableEq S] (Q : Matrix S S ℝ) [RowStochastic Q] :
    ∀ n (x y : S → ℝ),
      ‖WithLp.toLp 1 (x ᵥ* Q ^ n - y ᵥ* Q ^ n)‖₊ ≤ ‖WithLp.toLp 1 (x - y)‖₊ := by
  intro n x y
  exact smat_nonexpansive_in_l1 (Q ^ n) x y

/-- The right action of a row-stochastic matrix on the ℓ¹ probability simplex. -/
def smat_as_operator (P : Matrix S S ℝ) [RowStochastic P] :
    ↑(Simplex S) → ↑(Simplex S) :=
  fun μ => ⟨toLp 1 (μ.val.ofLp ᵥ* P), svec_mul_smat_is_svec μ.val.ofLp P⟩

/-- The coordinates of the simplex operator are the row-vector product with `P`. -/
lemma smat_as_operator_apply (P : Matrix S S ℝ) [RowStochastic P]
    (μ : ↑(Simplex S)) :
    (smat_as_operator P μ).val.ofLp = μ.val.ofLp ᵥ* P :=
  rfl

/-- Iterating the simplex operator `n` times is right multiplication by the `n`th matrix power. -/
lemma smat_as_operator_iter [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] (n : ℕ) :
    (smat_as_operator P)^[n] = fun μ =>
      ⟨toLp 1 (μ.val.ofLp ᵥ* P ^ n), svec_mul_smat_is_svec μ.val.ofLp (P ^ n)⟩ := by
  induction n
  case zero =>
    funext μ
    apply Subtype.ext
    simp
  case succ n ih =>
    funext μ
    rw [Function.iterate_succ_apply, ih]
    apply Subtype.ext
    change toLp 1 ((μ.val.ofLp ᵥ* P) ᵥ* P ^ n) = toLp 1 (μ.val.ofLp ᵥ* P ^ (n + 1))
    rw [vecMul_vecMul, pow_succ' P n]

/-- Under Doeblin minorization, the simplex operator is an ℓ¹ contraction with a positive factor. -/
theorem smat_contraction_in_simplex
  (P : Matrix S S ℝ) [RowStochastic P] [DoeblinMinorization P] :
    ∃ K, 0 < K ∧ ContractingWith K (smat_as_operator P)
  := by
    have hP := (inferInstance : RowStochastic P).stochastic
    obtain ⟨ε, ν, hεpos, hεlt1, hν, h_minorization⟩
      := (inferInstance : DoeblinMinorization P).minorize
    have hnonzero: 1 - ε ≠ 0 := by linarith
    let Q := (1 - ε)⁻¹ • (P - ε • broadcast ν)
    have h_decomp : P = ε • (broadcast ν) + (1 - ε) • Q := by
      unfold Q; simp [hnonzero];
    have hε0 : 0 ≤ 1 - ε := by linarith

    have hQ : RowStochastic Q := by
      constructor; intro i; constructor
      case nonneg =>
        unfold Q
        intro j
        unfold broadcast
        simp
        have hinv_nonneg : 0 ≤ (1 - ε)⁻¹ := by
          exact inv_nonneg.mpr hε0
        have hdiff_nonneg : 0 ≤ P i j - ε * ν j := by
          have := h_minorization i j
          exact sub_nonneg.mpr this
        exact mul_nonneg hinv_nonneg hdiff_nonneg
      case rowsum =>
        unfold Q
        unfold broadcast
        simp
        simp [mul_sub]
        set a := (1 - ε)⁻¹
        calc
          ∑ x, a * P i x - ∑ x, a * (ε * ν x)
        _ = ∑ x, P i x * a - ∑ x, ν x * ε * a := by simp [mul_comm]
        _ = (∑ x, P i x) * a - (∑ x, ν x) * ε * a := by simp [sum_mul]
        _ = a - ε * a := by simp [(hP i).rowsum, hν.rowsum]
        _ = 1 * a - ε * a := by simp
        _ = (1 - ε) * a := by rw [sub_mul]
        _ = 1 := by unfold a; simp [hnonzero]

    let K : ℝ≥0 := ⟨1 - ε, hε0⟩
    refine ⟨?K, ?hKpos, ?hK⟩
    case K => exact K
    case hKpos =>
      unfold K;
      have : 0 < 1 - ε := by linarith
      exact_mod_cast this
    case hK =>
      unfold ContractingWith
      unfold LipschitzWith
      unfold smat_as_operator
      refine ⟨?hKlt1, ?hLip⟩
      case hLip =>
        intro x y
        have hx_sum : ∑ i, x.val.ofLp i = 1 := (x.property).2
        have hy_sum : ∑ i, y.val.ofLp i = 1 := (y.property).2
        have hxB : x.val.ofLp ᵥ* broadcast ν = ν := by
          funext j
          simp [vecMul_broadcast, hx_sum]
        have hyB : y.val.ofLp ᵥ* broadcast ν = ν := by
          funext j
          simp [vecMul_broadcast, hy_sum]
        have hxP : x.val.ofLp ᵥ* P =
          ε • (x.val.ofLp ᵥ* broadcast ν) + (1 - ε) • (x.val.ofLp ᵥ* Q) := by
          rw [h_decomp]
          simp [Matrix.vecMul_add, vecMul_smul]
        have hyP : y.val.ofLp ᵥ* P =
          ε • (y.val.ofLp ᵥ* broadcast ν) + (1 - ε) • (y.val.ofLp ᵥ* Q) := by
          rw [h_decomp]
          simp [Matrix.vecMul_add, vecMul_smul]
        have diff_eq :
            (x.val.ofLp ᵥ* P) - (y.val.ofLp ᵥ* P)
            = (1 - ε) • ((x.val.ofLp ᵥ* Q) - (y.val.ofLp ᵥ* Q)) := by
          calc
            (x.val.ofLp ᵥ* P) - (y.val.ofLp ᵥ* P)
          _ = (ε • (x.val.ofLp ᵥ* broadcast ν) + (1 - ε) • (x.val.ofLp ᵥ* Q))
              - (ε • (y.val.ofLp ᵥ* broadcast ν) + (1 - ε) • (y.val.ofLp ᵥ* Q)) := by
              simp [hxP, hyP]
          _ = ε • ((x.val.ofLp ᵥ* broadcast ν) - (y.val.ofLp ᵥ* broadcast ν))
              + (1 - ε) • ((x.val.ofLp ᵥ* Q) - (y.val.ofLp ᵥ* Q)) := by
              simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
                    sub_eq_add_neg]
          _ = (1 - ε) • ((x.val.ofLp ᵥ* Q) - (y.val.ofLp ᵥ* Q)) := by
              simp [hxB, hyB]

        have hxynorm : ‖WithLp.toLp 1 (x.val.ofLp ᵥ* P - y.val.ofLp ᵥ* P)‖₊
          ≤ K * ‖WithLp.toLp 1 (x.val.ofLp - y.val.ofLp)‖₊ := by
            rw [diff_eq, toLp_smul, nnnorm_smul, Real.nnnorm_of_nonneg hε0]
            exact _root_.mul_le_mul_right
              (@smat_nonexpansive_in_l1 S _ Q hQ x.val.ofLp y.val.ofLp) K

        change edist (toLp 1 (x.val.ofLp ᵥ* P)) (toLp 1 (y.val.ofLp ᵥ* P)) ≤
          (K : ENNReal) * edist x.val y.val
        rw [edist_nndist, edist_nndist x.val y.val]
        simp only [nndist_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        simpa only [toLp_sub, toLp_ofLp] using hxynorm
      case hKlt1 =>
        unfold K
        have : 1 - ε < 1 := by linarith
        exact this

end contraction

section stationary_distribution

/-- A row vector is stationary for a matrix if right multiplication leaves it fixed. -/
class Stationary (μ : S → ℝ) (P : Matrix S S ℝ) : Prop where
  stationary : μ ᵥ* P = μ

variable [DecidableEq S]

/-- A stationary probability vector is stationary for every natural power of its transition matrix. -/
lemma multi_step_stationary
  (μ : S → ℝ) [StochasticVec μ]
  (P : Matrix S S ℝ) [RowStochastic P]
  (n : ℕ) [Stationary μ P] :
  Stationary μ (P ^ n) := by
  constructor
  induction n with
  | zero =>
    simp [Matrix.vecMul_one]
  | succ n ih =>
    have := (inferInstance : Stationary μ P).stationary
    rw [pow_succ, ←vecMul_vecMul, ih, this]

/-- Every coordinate of a stationary probability vector for an irreducible matrix is positive. -/
theorem pos_of_stationary
  (μ : S → ℝ) [StochasticVec μ]
  (P : Matrix S S ℝ) [RowStochastic P] [Irreducible P]
  [Stationary μ P] :
  ∀ s, 0 < μ s := by
  by_contra h
  push Not at h
  set s := h.choose with hsdef
  have hμ := (inferInstance : StochasticVec μ)
  have hs : μ s = 0 := by
    have := hμ.nonneg s
    linarith [h.choose_spec]
  have hμ0 : ∀ s', μ s' = 0 := by
    intro s'
    have := (inferInstance : Irreducible P).irreducible s' s
    obtain ⟨n, hn⟩ := this
    obtain hPn := (multi_step_stationary μ P n).stationary
    have := congrFun hPn s
    simp [vecMul, dotProduct] at this
    rw [hs] at this
    have := (sum_eq_zero_iff_of_nonneg ?_).mp this s' ?_
    simp at this
    apply (or_iff_left ?_).mp this
    simp [hn.ne']
    intro i hi
    apply mul_nonneg
    apply hμ.nonneg
    have := (inferInstance : RowStochastic (P ^ n)).stochastic
    apply (this i).nonneg
    simp
  have := hμ.rowsum
  simp_rw [hμ0] at this
  simp at this


/-- The Cesàro average of the iterates from time zero through time `n`. -/
noncomputable def cesaro_average
  (x₀ : S → ℝ) [StochasticVec x₀]
  (P : Matrix S S ℝ) [RowStochastic P] (n : ℕ)
  : S → ℝ :=
  (n + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), x₀ ᵥ* (P ^ k)

/-- Each Cesàro average of the iterates of a probability vector is a probability vector. -/
lemma cesaro_average_is_svec
  (x₀ : S → ℝ) [StochasticVec x₀]
  (P : Matrix S S ℝ) [RowStochastic P] (n : ℕ)
  : StochasticVec (cesaro_average x₀ P n) := by
  constructor
  case nonneg =>
    intro i
    simp [cesaro_average]
    apply mul_nonneg
    case ha => exact inv_nonneg.mpr (by linarith)
    case hb =>
      apply sum_nonneg
      intro k hk
      exact (svec_mul_smat_is_svec x₀ (P ^ k)).nonneg i
  case rowsum =>
    unfold cesaro_average
    simp
    rw [←mul_sum]
    rw [Finset.sum_comm]
    have : ∑ k ∈ Finset.range (n + 1), ∑ i, (x₀ ᵥ* (P ^ k)) i = n + 1 := by calc
         ∑ k ∈ Finset.range (n + 1), ∑ i, (x₀ ᵥ* (P ^ k)) i
       _ = ∑ k ∈ Finset.range (n + 1), 1 := by
           apply sum_congr rfl
           intro k hk
           exact (svec_mul_smat_is_svec x₀ (P ^ k)).rowsum
       _ = n + 1 := by simp
    rw [this, mul_comm]
    apply mul_inv_cancel₀
    linarith

/-- The one-step change of the Cesàro average through time `n` has ℓ¹ norm at most `2 / (n + 1)`. -/
lemma cesaro_average_almost_invariant
  (x₀ : S → ℝ) [StochasticVec x₀] (P : Matrix S S ℝ) [RowStochastic P]
  : ∀ n, ‖toLp 1 (cesaro_average x₀ P n ᵥ* P - cesaro_average x₀ P n)‖ ≤ 2 / (n + 1) := by
    intro n
    unfold cesaro_average
    rw [smul_sum, sum_vecMul, ←sum_sub_distrib]
    rw [sum_congr rfl _]
    rotate_right 1
    intro s hs
    rw [smul_vecMul, vecMul_vecMul, ←pow_succ, ←smul_sub]
    rw [←smul_sum, sum_range_sub (f := fun k => x₀ ᵥ* P ^ k) (n + 1), toLp_smul, norm_smul]
    simp
    have hn : 0 < (n : ℝ) + 1 := by linarith
    rw [abs_of_pos hn]
    apply le_of_mul_le_mul_of_pos_left (a := (n : ℝ) + 1)
    case a0 => exact hn
    case bc =>
      simp [←mul_assoc, mul_inv_cancel₀ hn.ne', mul_div_assoc']
      simp [mul_div_cancel_left₀ _ hn.ne']
      have : ‖WithLp.toLp 1 (x₀ ᵥ* P ^ (n + 1) - x₀)‖₊ ≤ 2 := by calc
          ‖WithLp.toLp 1 (x₀ ᵥ* P ^ (n + 1) - x₀)‖₊
        _ ≤ ‖WithLp.toLp 1 (x₀ ᵥ* P ^ (n + 1))‖₊ + ‖WithLp.toLp 1 x₀‖₊ := by
          simpa only [toLp_sub] using nnnorm_sub_le (toLp 1 (x₀ ᵥ* P ^ (n + 1))) (toLp 1 x₀)
        _ = 1 + 1 := by
          simp [l1_norm_eq_one]
        _ = 2 := by ring
      exact_mod_cast this

variable [Nonempty S]

/-- The vector with constant coordinate equal to the reciprocal of the number of states. -/
noncomputable abbrev uniform_distribution : S → ℝ := fun _ => 1 / Fintype.card S

/-- The uniform vector is a probability vector on a nonempty finite state space. -/
instance instStochasticVecUniform_distribution : StochasticVec (S := S) uniform_distribution := by
  constructor
  case nonneg => intro s; simp [uniform_distribution]
  case rowsum =>
    simp [uniform_distribution, Finset.sum_const, Finset.card_univ]

/-- The uniform probability vector supplies an element of the simplex on a nonempty state space. -/
instance instNonemptyElemL1SpaceSimplex : Nonempty ↑(Simplex S) :=
  ⟨⟨toLp 1 uniform_distribution, instStochasticVecUniform_distribution⟩⟩

/-- Every row-stochastic matrix on a nonempty finite state space has a stationary probability vector. -/
theorem stationary_distribution_exists (P : Matrix S S ℝ) [RowStochastic P]
  : ∃ μ : S → ℝ, StochasticVec μ ∧ Stationary μ P := by
  let x₀ := uniform_distribution (S := S)
  let xn : ℕ → l1Space S := fun n => toLp 1 (cesaro_average x₀ P n)
  have hs := simples_is_compact (S := S)
  have hx : ∀ n, xn n ∈ (Simplex S) := by
    intro n; exact cesaro_average_is_svec x₀ P n
  obtain ⟨μ, hμ, hstationary⟩ := IsCompact.tendsto_subseq hs hx
  refine ⟨?μ, ?hμ, ?hstationary⟩
  case μ => exact μ.ofLp
  case hμ => exact hμ
  case hstationary =>
    constructor
    obtain ⟨nk, hn_increasing, hn_lim⟩ := hstationary
    let f : l1Space S → l1Space S := fun v => toLp 1 (v.ofLp ᵥ* P)
    have ha : Tendsto (fun n => ‖f (xn (nk n)) - xn (nk n)‖)
      atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      case g => exact fun n => 0
      case hg => simp
      case hgf => intro n; simp
      case h => exact fun n => 2 / (nk n + 1)
      case hh =>
        apply Metric.tendsto_atTop'.mpr
        intro ε hε
        obtain ⟨N, hN⟩ :=
          (hn_increasing.tendsto_atTop.eventually_ge_atTop
          (Nat.ceil (2 / ε))).exists
        refine ⟨?N, ?hN⟩
        case N => exact N
        case hN =>
          intro n hnge
          simp
          have hnkn : 0 < (nk n + 1 : ℝ) := by linarith
          simp [abs_of_pos hnkn]
          have := hn_increasing hnge
          have : (nk N : ℝ) < nk n := by exact_mod_cast this
          have : 2 / ε ≤ nk n := by
            have := Nat.ceil_le.mp hN
            linarith
          exact (div_lt_comm₀ (a := 2) (hb := hnkn) hε.lt).mpr (by linarith)
      case hfh =>
        intro n; simp;
        have := cesaro_average_almost_invariant x₀ P (nk n)
        simpa only [xn, f, ofLp_toLp, toLp_sub] using this
    have hzero : Tendsto (fun n => f (xn (nk n)) - xn (nk n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ha
    have hf : Continuous f :=
      (PiLp.continuous_toLp 1 _).comp
        ((PiLp.continuous_ofLp 1 _).matrix_vecMul continuous_const)
    have hlim : Tendsto (fun n => f (xn (nk n)) - xn (nk n)) atTop (𝓝 (f μ - μ)) :=
      ((hf.tendsto μ).comp hn_lim).sub hn_lim
    have heq : f μ = μ := sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
    exact congrArg WithLp.ofLp heq

/-- An irreducible aperiodic stochastic matrix on a nonempty finite state space has a unique
stationary probability vector. -/
theorem stationary_distribution_uniquely_exists
  (P : Matrix S S ℝ) [RowStochastic P] [Aperiodic P] [Irreducible P]
  : ∃! μ : S → ℝ, StochasticVec μ ∧ Stationary μ P := by
  obtain ⟨μ, hμ, hμstationary⟩ := stationary_distribution_exists P
  refine ⟨μ, ?hμ, ?huniq⟩
  case hμ => simp; exact ⟨hμ, hμstationary⟩
  case huniq =>
    intro ν hν
    obtain ⟨hν, hνstationary⟩ := hν
    obtain ⟨N, _, hN⟩ := smat_minorizable_with_large_pow P
    let f := smat_as_operator (P ^ N)
    obtain ⟨K, _, hf⟩ := @smat_contraction_in_simplex S _ (P ^ N) _ hN
    have : IsFixedPt f ⟨toLp 1 μ, hμ⟩ := by
      apply Subtype.ext
      exact congrArg (toLp 1) (@multi_step_stationary S _ _ μ hμ P _ N hμstationary).stationary
    have hνfixed : IsFixedPt f ⟨toLp 1 ν, hν⟩ := by
      apply Subtype.ext
      exact congrArg (toLp 1) (@multi_step_stationary S _ _ ν hν P _ N hνstationary).stationary
    exact congrArg (fun x : ↑(Simplex S) => x.val.ofLp) (hf.fixedPoint_unique' hνfixed this)

/-- Geometric mixing bounds the ℓ¹ distance to a stationary probability vector by `C * ρ ^ n`,
with `C > 0` and `0 < ρ < 1` independent of the initial probability vector and time `n`. -/
class GeometricMixing
  (P : Matrix S S ℝ) [RowStochastic P]
  : Prop where
  mixing : ∃ (C : ℝ) (ρ : ℝ) (μ : S → ℝ),
    0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ StochasticVec μ ∧ Stationary μ P ∧
    ∀ (x : S → ℝ) [StochasticVec x] (n : ℕ),
      (‖WithLp.toLp 1 (x ᵥ* (P ^ n) - μ)‖₊ : ℝ) ≤ C * ρ ^ n

/-- An irreducible aperiodic stochastic matrix on a nonempty finite state space mixes geometrically. -/
instance instGeometricMixingOfAperiodicOfIrreducible (P : Matrix S S ℝ) [RowStochastic P] [Aperiodic P] [Irreducible P]
  : GeometricMixing P := by
  obtain ⟨μ, hμ, hμstationary⟩ := stationary_distribution_exists P
  obtain ⟨N, hNge1, hN⟩ := smat_minorizable_with_large_pow P
  have hNpos : 0 < N := by linarith
  let f := smat_as_operator (P ^ N)
  obtain ⟨K, hKpos, hf⟩ := @smat_contraction_in_simplex S _ (P ^ N) _ hN
  have : IsFixedPt f ⟨toLp 1 μ, hμ⟩ := by
    apply Subtype.ext
    exact congrArg (toLp 1) (@multi_step_stationary S _ _ μ hμ P _ N hμstationary).stationary
  have hμfixed := fixedPoint_unique hf this

  have hKle1 := NNReal.coe_le_coe.mpr hf.1.le
  conv_rhs at hKle1 => simp

  constructor
  refine ⟨?C, ?ρ, ?μ, ?hCpos, ?hρpos, ?hρlt1, ?hμ, ?hμstationary, ?hmixing⟩
  case C => exact 2 / K / (1 - K)
  case ρ => exact K ^ (1 / (N : ℝ))
  case μ => exact μ
  case hCpos =>
    have h₁ : 0 < 1 - (K : ℝ) := by simp [hf.1]
    have h₂ : 0 < 2 / (K : ℝ) := by simp [hKpos]
    apply @_root_.mul_pos
    exact h₂
    simp [h₁]
  case hρpos => apply Real.rpow_pos_of_pos hKpos
  case hρlt1 =>
    have : (K : ℝ) < 1 := by simp [hf.1]
    apply Real.rpow_lt_one
    simp
    simp [hf.1]
    simp [hNpos]
  case hμ => exact hμ
  case hμstationary => exact hμstationary
  case hmixing =>
    intro x₀ hx₀ n
    have hrate := apriori_dist_iterate_fixedPoint_le hf ⟨toLp 1 x₀, hx₀⟩ (n / N)
    rw [←hμfixed] at hrate
    simp [smat_as_operator] at hrate
    rw [smat_as_operator_iter (P ^ N) (n / N)] at hrate
    simp at hrate

    calc
        toReal ‖WithLp.toLp 1 (x₀ ᵥ* P ^ n - μ)‖₊
      _ ≤ toReal ‖WithLp.toLp 1 (x₀ ᵥ* (P ^ N) ^ (n / N) - μ)‖₊ := by
        have hPn : P ^ n = (P ^ N) ^ (n / N) * P ^ (n % N) := by
          conv_lhs => rw [←Nat.div_add_mod n N, pow_add, pow_mul]
        conv_lhs =>
          rw [hPn, ←vecMul_vecMul]
          rw [←(@multi_step_stationary S _ _ μ hμ P _ (n % N) hμstationary).stationary]
        exact smat_nonexpansive_in_l1 (P ^ (n % N)) (x₀ ᵥ* (P ^ N) ^ (n / N)) μ
      _ ≤ toReal ‖WithLp.toLp 1 (x₀ - x₀ ᵥ* P ^ N)‖₊ * K ^ (n / N) / (1 - K) := by
        exact hrate
      _ ≤ 2 * K ^ (n / N) / (1 - K) := by
        have : ‖WithLp.toLp 1 (x₀ - x₀ ᵥ* P ^ N)‖₊ ≤ 2 := by calc
            ‖WithLp.toLp 1 (x₀ - x₀ ᵥ* P ^ N)‖₊
          _ ≤ ‖WithLp.toLp 1 x₀‖₊ + ‖WithLp.toLp 1 (x₀ ᵥ* P ^ N)‖₊ := by
            simpa only [toLp_sub] using nnnorm_sub_le (toLp 1 x₀) (toLp 1 (x₀ ᵥ* P ^ N))
          _ = 1 + 1 := by
            rw [@l1_norm_eq_one S _ x₀ hx₀,
              @l1_norm_eq_one S _ (x₀ ᵥ* P ^ N) (@svec_mul_smat_is_svec S _ x₀ hx₀ (P ^ N) _)]
          _ = 2 := by ring
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)) (by linarith)
      _ ≤ 2 * K ^ (((n : ℝ) / N) - 1) / (1 - K) := by
        set z : ℕ := n / N
        set z' : ℝ := (n : ℝ) / N
        have : z ≥ z' - 1 := by
          have : n < (z + 1) * N := by calc
              n
            _ = z * N + n % N := (Nat.div_add_mod' n N).symm
            _ < z * N + N := by
              have := Nat.mod_lt n hNpos.gt
              linarith
            _ = (z + 1) * N := by
              simp [Nat.succ_mul, Nat.add_comm]
          have : (n : ℝ) ≤ (z + 1) * (N : ℝ) := by
            exact_mod_cast (Nat.le_of_lt this)
          rw [mul_comm] at this
          have := (div_le_iff₀' (c := (N : ℝ)) (a := (z + 1 : ℝ)) (b := (n : ℝ)) (by exact_mod_cast hNpos)).mpr this
          linarith
        have : (K : ℝ) ^ z ≤ (K : ℝ) ^ (z' - 1) := by
          have := Real.rpow_le_rpow_of_exponent_le_or_ge
            (x := (K : ℝ)) (y := (z : ℝ)) (z := z' - 1) (h := by
            apply Or.inr; refine ⟨hKpos, hKle1, this.le⟩)
          exact_mod_cast this
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left this (by norm_num)) (by linarith)
      _ = (2 / K / (1 - K)) * (K ^ (1 / (N : ℝ))) ^ n := by
        have := Real.rpow_sub hKpos ((n : ℝ) / N) 1
        simp at this
        rw [this, mul_div_assoc', mul_div_right_comm]
        rw [mul_div_right_comm]
        simp
        apply Or.inl
        rw [div_eq_mul_one_div, mul_comm]
        simp
        rw [Real.rpow_mul (hx := by simp)]
        simp

end stationary_distribution

end StochasticMatrix
