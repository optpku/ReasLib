/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableIntegral

import ReasLib.MeasureTheory.Measure.Prod
import ReasLib.Probability.Kernel.ConditionalExpectation
import ReasLib.Probability.Process.Filtration
import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.Probability.ReinforcementLearning.MeasureTheory.Function.L1Space.Integrable
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Trajectory

/-!
# Conditional expectation of updates along Markov trajectories

Conditioning on a finite history fixes the history statistic and averages the update
over the transition law of the later state.
-/

open RLTheory MeasureTheory Filtration ProbabilityTheory ProbabilityTheory.Kernel Finset Preorder
  Filter MarkovChain
open scoped ProbabilityTheory

namespace StochasticApproximation

universe u
variable {d : ℕ}
variable {S : Type u}

/-- Apply `φ` to the statistic `φ₁` of the history through time `n` and the state at
time `m`, where `n ≤ m`. -/
noncomputable def iterates_update
  {α β : Type*}
  {n : ℕ}
  {m : ℕ}
  (hnm : n ≤ m)
  (φ : α × S → β)
  (φ₁ : (Iic n → S) → α)
  : (ℕ → S) → β := by
  let f₁ := (Iic m).restrict (π := X S)
  let last := fun x : Iic m → S => x ⟨m, by simp⟩
  let f₂ : (Iic m → S) → (α × S) := fun h =>
    ⟨φ₁ (frestrictLe₂ hnm (π := X S) h), last h⟩
  exact fun x => φ (f₂ (f₁ x))

/-- Evaluating an update reads the statistic from the prefix through `n` and the state
from coordinate `m`. -/
theorem iterates_update_apply {α β : Type*} {n m : ℕ} (hnm : n ≤ m)
    (φ : α × S → β) (φ₁ : (Iic n → S) → α) (x : ℕ → S) :
    iterates_update hnm φ φ₁ x = φ (φ₁ (frestrictLe n x), x m) :=
  rfl

variable [MeasurableSpace S]

/-- For a trajectory with fixed initial history `x₀`, the conditional expectation of an
integrable update given the history through `n` integrates the later state against the
`(m - n)`-step law from the time-`n` state. -/
theorem condExp_iterates_update_fixed
  [MeasurableSingletonClass S]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup β]
  [NormedSpace ℝ β] [CompleteSpace β] [BorelSpace β] [SecondCountableTopology β]
  (M : HomMarkovChainSpec S)
  {n m : ℕ}
  (hnm : n ≤ m)
  (x₀ : Iic 0 → S)
  (φ : α × S → β)
  (φ₁ : (Iic n → S) → α)
  (hφm : Measurable φ)
  (hφ₁m : Measurable φ₁)
  (hInt : Integrable
    (iterates_update hnm φ φ₁) (traj_prob₀ M x₀))
  : (traj_prob₀ M x₀ : Measure (ℕ → S))[iterates_update hnm φ φ₁| piLE n]
  =ᵐ[(traj_prob₀ M x₀ : Measure (ℕ → S))]
    fun x => ∫ s, φ ((φ₁ (frestrictLe n x)), s) ∂ M.kernel.iter (m - n) (x n)
  := by
  rw [traj_prob₀_toMeasure] at hInt ⊢
  have hcond := condExp_traj (X := X S) (κ := expand_kernel M)
    (x₀ := x₀) (f := iterates_update hnm φ φ₁) (Nat.zero_le n) hInt
  refine hcond.trans ?_
  refine Eventually.of_forall fun x ↦ ?_
  let history := frestrictLe (π := X S) n x
  let last : (Iic m → S) → S := fun y ↦ y ⟨m, mem_Iic.2 le_rfl⟩
  let statistic : (Iic m → S) → α := φ₁ ∘ frestrictLe₂ (π := X S) hnm
  let κ := partialTraj (X := X S) (expand_kernel M) n m
  let μ := κ history
  have hlast : Measurable last := measurable_pi_apply _
  have hpair : Measurable (fun y ↦ (statistic y, last y)) :=
    (hφ₁m.comp (measurable_frestrictLe₂ hnm)).prodMk hlast
  have hprefix : Measurable (frestrictLe₂ (π := X S) hnm) := measurable_frestrictLe₂ hnm
  have hfixed : ∀ᵐ y ∂μ, statistic y = φ₁ history := by
    have hmap : μ.map (frestrictLe₂ (π := X S) hnm) = Measure.dirac history := by
      change (κ history).map (frestrictLe₂ (π := X S) hnm) = _
      rw [← Kernel.map_apply κ hprefix history]
      dsimp only [κ]
      rw [partialTraj_map_frestrictLe₂, partialTraj_self, Kernel.id_apply]
    have h : ∀ᵐ y ∂μ.map (frestrictLe₂ (π := X S) hnm), y = history := by
      rw [hmap]
      exact (ae_dirac_iff (measurableSet_singleton history)).2 rfl
    exact ((ae_map_iff hprefix.aemeasurable (measurableSet_singleton history)).1 h).mono
      fun y hy ↦ congrArg φ₁ hy
  have hmarginal : μ.map last = M.kernel.iter (m - n) (x n) := by
    change (κ history).map last = _
    rw [← Kernel.map_apply κ hlast history]
    exact DFunLike.congr_fun (partialTraj_map_last_eq_iter M.kernel M.markov_kernel hnm) history
  calc
    ∫ y, iterates_update hnm φ φ₁ y ∂traj (expand_kernel M) n history =
        ∫ y, φ (statistic y, last y) ∂μ := by
      have hm := traj_map_frestrictLe_apply (κ := expand_kernel M) n m history
      change _ = ∫ y, φ (statistic y, last y) ∂partialTraj (expand_kernel M) n m history
      rw [← hm]
      exact (integral_map (measurable_frestrictLe (X := X S) m).aemeasurable
        (hφm.comp hpair).aestronglyMeasurable).symm
    _ = ∫ z, φ z ∂μ.map (fun y ↦ (statistic y, last y)) :=
      (integral_map hpair.aemeasurable hφm.aestronglyMeasurable).symm
    _ = ∫ z, φ z ∂(Measure.dirac (φ₁ history)).prod (μ.map last) := by
      rw [Measure.map_prodMk_dirac hfixed hlast]
    _ = ∫ y, φ (φ₁ history, y) ∂M.kernel.iter (m - n) (x n) := by
      rw [Measure.dirac_prod]
      calc
        ∫ z, φ z ∂(μ.map last).map (Prod.mk (φ₁ history)) =
            ∫ y, φ (φ₁ history, y) ∂μ.map last :=
          integral_map measurable_prodMk_left.aemeasurable hφm.aestronglyMeasurable
        _ = _ := by rw [hmarginal]

private lemma measurable_φ_integral_kernel
    {M : HomMarkovChainSpec S} {Z : Type*} [MeasurableSpace Z] {n m : ℕ}
    {φ : Z × S → E d} {φ₁ : (Iic n → S) → Z} (hφm : Measurable φ)
    (hφ₁m : Measurable φ₁) :
    Measurable[piLE n] fun x ↦
      ∫ s, φ (φ₁ (frestrictLe (π := X S) n x), s) ∂M.kernel.iter (m - n) (x n) := by
  have := M.markov_kernel
  let κ : Kernel[piLE n] (ℕ → S) S :=
    (M.kernel.iter (m - n)).comap (fun x : (ℕ → S) ↦ x n)
      (measurable_pi_apply_piLE (X := X S) le_rfl)
  have hφ : Measurable[MeasurableSpace.prod (piLE (X := X S) n) ‹MeasurableSpace S›]
      (fun p : (ℕ → S) × S ↦ φ (φ₁ (frestrictLe n p.1), p.2)) :=
    hφm.comp (((hφ₁m.comp (measurable_frestrictLe_piLE n)).comp measurable_fst).prodMk
      measurable_snd)
  exact (hφ.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private lemma integrable_φ_integral_kernel
    {M : HomMarkovChainSpec S} {Z : Type*} [MeasurableSpace Z] {n m : ℕ}
    {φ : Z × S → E d} {φ₁ : (Iic n → S) → Z} (hφm : Measurable φ)
    (hbdd : ∃ C, ∀ ω s, ‖φ.curry (φ₁ (frestrictLe (π := X S) n ω)) s‖ ≤ C)
    (hφ₁m : Measurable φ₁) {μ : Measure (ℕ → S)} [IsFiniteMeasure μ] :
    Integrable (fun x ↦ ∫ s, φ (φ₁ (frestrictLe n x), s) ∂M.kernel.iter (m - n) (x n)) μ := by
  have := M.markov_kernel
  refine integrable_of_norm_le
    ((measurable_φ_integral_kernel hφm hφ₁m).mono (piLE.le n) le_rfl).aestronglyMeasurable ?_
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, Eventually.of_forall fun x ↦ ?_⟩
  simpa using norm_integral_le_of_norm_le_const
    (μ := M.kernel.iter (m - n) (x n)) (ae_of_all _ (hC x))

/-- Measurable history statistics and a measurable update map yield a measurable path update. -/
theorem measurable_iterates_update {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]
    {n m : ℕ} (hnm : n ≤ m) {φ : Z × S → B} {φ₁ : (Iic n → S) → Z}
    (hφm : Measurable φ) (hφ₁m : Measurable φ₁) :
    Measurable (iterates_update hnm φ φ₁) := by
  change Measurable (fun x : ℕ → S ↦ φ (φ₁ (frestrictLe n x), x m))
  exact hφm.comp ((hφ₁m.comp (measurable_frestrictLe n)).prodMk (measurable_pi_apply m))

/-- A measurable update that is uniformly bounded over histories and states is integrable
under any finite path measure. -/
theorem integrable_iterates_update {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]
    [NormedAddCommGroup B] [BorelSpace B] [SecondCountableTopology B]
    {n m : ℕ} (hnm : n ≤ m) {φ : Z × S → B} {φ₁ : (Iic n → S) → Z}
    (hφm : Measurable φ)
    (hbdd : ∃ C, ∀ ω s, ‖φ.curry (φ₁ (frestrictLe (π := X S) n ω)) s‖ ≤ C)
    (hφ₁m : Measurable φ₁) {μ : Measure (ℕ → S)} [IsFiniteMeasure μ] :
    Integrable (iterates_update hnm φ φ₁) μ := by
  refine integrable_of_norm_le (measurable_iterates_update hnm hφm hφ₁m).aestronglyMeasurable ?_
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, Eventually.of_forall fun x ↦ ?_⟩
  simpa only [iterates_update_apply, Function.curry_apply] using hC x (x m)

/-- For a homogeneous Markov chain with an arbitrary initial law, the conditional expectation
of a bounded, measurable Euclidean-valued update given the history through `n` is the
integral of that update against the `(m - n)`-step law from the time-`n` state. -/
theorem condExp_iterates_update
  [MeasurableSingletonClass S]
  {Z : Type*} [MeasurableSpace Z]
  (M : HomMarkovChainSpec S)
  {n m : ℕ}
  (hnm : n ≤ m)
  (φ : Z × S → E d)
  (φ₁ : (Iic n → S) → Z)
  (hφm : Measurable φ)
  (hbdd : ∃ C, ∀ ω s, ‖φ.curry (φ₁ (frestrictLe (π := X S) n ω)) s‖ ≤ C)
  (hφ₁m : Measurable φ₁)
  (hInt : ∀ x₀, Integrable
    (iterates_update hnm φ φ₁) (traj_prob₀ M x₀))
  : (traj_prob M : Measure (ℕ → S))[iterates_update hnm φ φ₁| piLE n]
  =ᵐ[(traj_prob M : Measure (ℕ → S))]
    fun x => ∫ s, φ ((φ₁ (frestrictLe n x)), s) ∂ M.kernel.iter (m - n) (x n) := by
  rw [traj_prob_toMeasure, Kernel.trajMeasure]
  refine Measure.condExp_comp_eq_of_condExp_eq (piLE.le n)
    (integrable_iterates_update hnm hφm hbdd hφ₁m)
    (integrable_φ_integral_kernel hφm hbdd hφ₁m)
    (measurable_φ_integral_kernel hφm hφ₁m).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x₀ ↦ condExp_iterates_update_fixed M hnm x₀ φ φ₁ hφm hφ₁m
    (hInt x₀)

end StochasticApproximation
