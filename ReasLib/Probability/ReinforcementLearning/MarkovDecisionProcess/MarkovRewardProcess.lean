/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real

import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.MeasureTheory.MeasurableSpace.Prod
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Defs
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Finite.Defs
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Trajectory
import ReasLib.Probability.ReinforcementLearning.Data.Matrix.PosDef

/-!
Finite Markov reward processes, weighted norms, and sample laws.
-/

open ENNReal Real Finset Filter TopologicalSpace Filter MeasureTheory.Filtration MeasureTheory ProbabilityTheory StochasticMatrix Preorder RLTheory Matrix EuclideanSpace
open scoped MeasureTheory ProbabilityTheory Topology InnerProductSpace RealInnerProductSpace

namespace ReinforcementLearning

universe u
variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S]
variable [MeasurableSpace S] [MeasurableSingletonClass S]

variable {d : ℕ}

structure FiniteMRP where
  M : MarkovChain.HomMarkovChainSpec S
  hM : StochasticMatrix.Irreducible (MarkovChain.Finite.kernel_mat M) ∧
    StochasticMatrix.Aperiodic (MarkovChain.Finite.kernel_mat M)
  γ : ℝ
  hγ : 0 ≤ γ ∧ γ < 1
  r : S → ℝ

variable {MRP : FiniteMRP (S := S)}

noncomputable def FiniteMRP.P : Matrix S S ℝ :=
  MarkovChain.Finite.kernel_mat MRP.M

instance : RowStochastic MRP.P := by
  simp [FiniteMRP.P]
  infer_instance

instance : StochasticMatrix.Irreducible MRP.P := by
  simp [FiniteMRP.P]
  exact MRP.hM.1

noncomputable def FiniteMRP.p₀ : S → ℝ :=
  MarkovChain.Finite.init_vec MRP.M

instance : StochasticVec MRP.p₀ := by
  simp [FiniteMRP.p₀]
  infer_instance

noncomputable def FiniteMRP.μ : S → ℝ :=
  (stationary_distribution_exists MRP.P).choose

instance : StochasticVec MRP.μ :=
  (stationary_distribution_exists MRP.P).choose_spec.1

instance : Stationary MRP.μ MRP.P := by
  exact (stationary_distribution_exists MRP.P).choose_spec.2

lemma FiniteMRP.mixing :
  ∃ ρ C, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ s n,
    ∑ s', |(MRP.P ^ n) s s' - MRP.μ s'| ≤ C * ρ ^ n := by
  have : StochasticMatrix.Irreducible MRP.P := by infer_instance
  have : StochasticMatrix.Aperiodic MRP.P := by exact MRP.hM.2
  have hP : GeometricMixing MRP.P := by infer_instance
  obtain ⟨C, ρ, μ, _, _, _, hμ, hμP, hmix⟩ := hP
  use ρ, C
  constructor; simpa
  constructor; simpa
  constructor; linarith
  intro s n
  have : μ = MRP.μ := by
    have := stationary_distribution_uniquely_exists MRP.P
    obtain ⟨μ', hμ', huniq⟩ := this
    simp at huniq
    have h₁ := huniq μ hμ hμP
    have h₂ := huniq MRP.μ ?_ ?_
    exact h₁.trans h₂.symm
    infer_instance
    infer_instance
  rw [←this]
  let x : S → ℝ := fun s' => if s' = s then 1 else 0
  have hx : StochasticVec x := by
    constructor
    intro s'
    unfold x
    by_cases h : s' = s
    simp [h]
    simp [h]
    simp [x]
  have := hmix x n
  simp [nnnorm, Norm.norm, vecMul, dotProduct, x] at this
  exact this

noncomputable def FiniteMRP.D : Matrix S S ℝ :=
  Matrix.diagonal MRP.μ

noncomputable def FiniteMRP.K : Matrix S S ℝ :=
  MRP.D * (MRP.γ • MRP.P - 1)

lemma FiniteMRP.posDef_of_D : PosDef MRP.D := by
  have hμpos := pos_of_stationary MRP.μ MRP.P
  exact PosDef.diagonal hμpos

noncomputable abbrev FiniteMRP.normedAddCommGroup (MRP : FiniteMRP (S := S)) :
  NormedAddCommGroup (S → ℝ) := by
  exact MRP.D.toNormedAddCommGroup MRP.posDef_of_D

noncomputable abbrev FiniteMRP.seminormedAddCommGroup (MRP : FiniteMRP (S := S)) :
  SeminormedAddCommGroup (S → ℝ) := by
  exact MRP.D.toSeminormedAddCommGroup MRP.posDef_of_D.posSemidef

noncomputable abbrev FiniteMRP.innerProductSpace (MRP : FiniteMRP (S := S)) :
  @InnerProductSpace ℝ (S → ℝ) _ MRP.seminormedAddCommGroup :=
  MRP.D.toInnerProductSpace MRP.posDef_of_D.posSemidef

local notation "⟪" x ", " y "⟫" =>
  @Inner.inner ℝ (S → ℝ) MRP.innerProductSpace.toInner x y

local notation (priority := 2000) "‖" x "‖" =>
  @Norm.norm (S → ℝ) MRP.seminormedAddCommGroup.toNorm x

lemma FiniteMRP.innder_def (x y : S → ℝ) :
  ⟪x, y⟫ = x ᵥ* MRP.D ⬝ᵥ y := by
  change (MRP.D *ᵥ y) ⬝ᵥ star x = x ᵥ* MRP.D ⬝ᵥ y
  rw [star_trivial, dotProduct_comm, dotProduct_mulVec]

lemma FiniteMRP.inner_eq_sum (x : S → ℝ) :
  ⟪x, x⟫ = ∑ s, MRP.μ s * x s ^ 2 := by
  rw [MRP.innder_def, FiniteMRP.D]
  simp only [dotProduct, vecMul_diagonal]
  exact sum_congr rfl (fun s _ => by ring)

lemma FiniteMRP.nonexpansive_P :
  ∀ v, ‖MRP.P *ᵥ v‖ ≤ ‖v‖ := by
  letI instSemi : SeminormedAddCommGroup (S → ℝ) := MRP.seminormedAddCommGroup
  letI : InnerProductSpace ℝ (S → ℝ) := MRP.innerProductSpace
  have hP := (inferInstance : RowStochastic MRP.P)
  intro v
  apply le_of_sq_le_sq
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  simp only [inner_eq_sum]
  simp only [RCLike.re_to_real]
  have := fun s => congrFun
    (inferInstance : Stationary MRP.μ MRP.P).stationary s
  conv_rhs =>
    congr; rfl; ext s'
    rw [←this s', vecMul, dotProduct, sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  simp_rw [mul_assoc]
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left
  simp [mulVec, dotProduct]
  have hrow := hP.stochastic s
  have hterm (j : S) : √(MRP.P s j) * (√(MRP.P s j) * v j) = MRP.P s j * v j := by
    rw [←mul_assoc, Real.mul_self_sqrt (hrow.nonneg j)]
  have hsq (j : S) : (√(MRP.P s j) * v j) ^ 2 = MRP.P s j * v j ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hrow.nonneg j)]
  simpa only [hterm, hsq, Real.sq_sqrt (hrow.nonneg _), hrow.rowsum, one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => √(MRP.P s j)) (fun j => √(MRP.P s j) * v j)
  apply (inferInstance : StochasticVec MRP.μ).nonneg
  apply @norm_nonneg _ instSemi.toSeminormedAddGroup v

lemma FiniteMRP.vecMul_DP_dotProduct_le_norm (v : S → ℝ) :
  v ᵥ* (MRP.D * MRP.P) ⬝ᵥ v ≤ v ᵥ* MRP.D ⬝ᵥ v := by
  letI instSemi : SeminormedAddCommGroup (S → ℝ) := MRP.seminormedAddCommGroup
  letI : InnerProductSpace ℝ (S → ℝ) := MRP.innerProductSpace
  rw [←MRP.innder_def, real_inner_self_eq_norm_sq]
  rw [←vecMul_vecMul, ←dotProduct_mulVec, ←MRP.innder_def]
  grw [real_inner_le_norm]
  grw [MRP.nonexpansive_P]
  rw [pow_two]
  apply @norm_nonneg _ instSemi.toSeminormedAddGroup v

instance : NegDefAsymm MRP.K := by
  have hμpos := pos_of_stationary MRP.μ MRP.P
  constructor
  constructor
  intro z hz
  rw [neg_mulVec, dotProduct_neg, FiniteMRP.K, Matrix.mul_sub,]
  simp
  rw [sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul]
  simp
  simp_rw [dotProduct_mulVec]
  grw [MRP.vecMul_DP_dotProduct_le_norm]
  apply mul_lt_of_lt_one_left
  rw [FiniteMRP.D]
  have := (PosDef.diagonal hμpos).dotProduct_mulVec_pos hz
  simp only [star_trivial] at this
  rw [dotProduct_mulVec] at this
  exact this
  exact MRP.hγ.2
  exact MRP.hγ.1

noncomputable def FiniteMRP.aug_chain_iid :
  MarkovChain.HomMarkovChainSpec (S × S) := by
  have hP : RowStochastic MRP.P := by infer_instance
  have hμ : StochasticVec MRP.μ := by infer_instance
  have μ : PMF (S × S) := by
    unfold PMF
    let f : S × S → ℝ≥0∞ := fun y => ENNReal.ofReal (MRP.μ y.1 * MRP.P y.1 y.2)
    use f
    have : ∑ y, f y = 1 := by
      simp [f]
      rw [←ENNReal.ofReal_sum_of_nonneg]
      simp
      rw [Fintype.sum_prod_type]
      simp
      apply sum_svec_mul_smat_eq_one
      intro y hy
      apply mul_nonneg
      apply hμ.nonneg
      apply (hP.stochastic y.1).nonneg
    rw [←this]
    apply hasSum_fintype
  let κ := Kernel.const (S × S) μ.toMeasure
  have M : MarkovChain.HomMarkovChainSpec (S × S) := by
    constructor
    case kernel => exact κ
    case init => exact ⟨μ.toMeasure, by infer_instance⟩
    case markov_kernel =>
      constructor
      intro s
      simp [κ]
      infer_instance
  exact M

noncomputable def FiniteMRP.iid_samples :=
  (MarkovChain.traj_prob MRP.aug_chain_iid).1

noncomputable def FiniteMRP.aug_chain_markov :
  MarkovChain.HomMarkovChainSpec (S × S) := by
  have hP : RowStochastic MRP.P := by infer_instance
  have hp₀ : StochasticVec MRP.p₀ := by infer_instance
  let init : PMF (S × S) := by
    unfold PMF
    let f : S × S → ℝ≥0∞ := fun y => ENNReal.ofReal (MRP.p₀ y.1 * MRP.P y.1 y.2)
    use f
    have : ∑ y, f y = 1 := by
      simp [f]
      rw [←ENNReal.ofReal_sum_of_nonneg]
      simp
      rw [Fintype.sum_prod_type]
      simp
      apply sum_svec_mul_smat_eq_one
      intro y hy
      apply mul_nonneg
      apply hp₀.nonneg
      apply (hP.stochastic y.1).nonneg
    rw [←this]
    apply hasSum_fintype
  let κ : Kernel (S × S) (S × S) := by
    let f : S × S → PMF (S × S) := fun y => by
        unfold PMF
        let f' : S × S → ℝ≥0∞ := fun z =>
          ENNReal.ofReal (if y.2 = z.1 then MRP.P z.1 z.2 else 0)
        use f'
        have : ∑ y, f' y = 1 := by
          simp [f']
          rw [←ENNReal.ofReal_sum_of_nonneg]
          simp
          simp [Fintype.sum_prod_type]
          apply (hP.stochastic y.2).rowsum
          intro z hz
          by_cases h : y.2 = z.1
          simp [h]
          apply (hP.stochastic z.1).nonneg
          simp [h]
        rw [←this]
        apply hasSum_fintype
    constructor
    case toFun => exact PMF.toMeasure ∘ f
    case measurable' =>
      apply measurable_of_countable
  constructor
  case init => exact ⟨init.toMeasure, by infer_instance⟩
  case kernel => exact κ
  case markov_kernel =>
    constructor
    intro y
    simp [κ]
    infer_instance

noncomputable def FiniteMRP.markov_samples :=
  (MarkovChain.traj_prob MRP.aug_chain_markov).1

open MarkovChain.Finite in
omit [Nonempty S] in
lemma FiniteMRP.aug_chain_markov_kmat_pow {n : ℕ} (hn : 1 ≤ n) :
  ∀ y z, (kernel_mat MRP.aug_chain_markov ^ n) y z
    = (MRP.P ^ (n - 1)) y.2 z.1 * MRP.P z.1 z.2 := by
  have hP : RowStochastic MRP.P := by infer_instance
  have hbase : ∀ y z, (kernel_mat MRP.aug_chain_markov ^ 1) y z
    = (MRP.P ^ (1 - 1)) y.2 z.1 * MRP.P z.1 z.2 := by
    intro y z
    rw [pow_one, pow_zero]
    change (MRP.aug_chain_markov.kernel y {z}).toReal = _
    have hkernel : MRP.aug_chain_markov.kernel y {z} =
        ENNReal.ofReal (if y.2 = z.1 then MRP.P z.1 z.2 else 0) := by
      dsimp [FiniteMRP.aug_chain_markov, Function.comp_def]
      rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
      rfl
    rw [hkernel, ENNReal.toReal_ofReal]
    · by_cases h : y.2 = z.1 <;> simp [Matrix.one_apply, h]
    · split_ifs
      · exact (hP.stochastic z.1).nonneg z.2
      · exact le_rfl
  refine Nat.le_induction hbase ?succ n hn
  case succ =>
    intro n hn ih y z
    rw [pow_add, Matrix.mul_apply]
    simp_rw [ih, hbase]
    simp [Matrix.one_apply, Fintype.sum_prod_type, ←sum_mul]
    apply Or.inl
    have : n = n - 1 + 1 := by omega
    conv_rhs =>
      rw [this, pow_add, Matrix.mul_apply]
    simp

end ReinforcementLearning
