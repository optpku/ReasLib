/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.Probability.Kernel.History
import ReasLib.MeasureTheory.Measure.Prod
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Defs
import ReasLib.Probability.ReinforcementLearning.MeasureTheory.Function.L1Space.Integrable

/-!
# Trajectory laws of homogeneous Markov chains

The one-step transition of a homogeneous Markov chain depends on the last state of its finite
history. The Ionescu–Tulcea construction gives a law on infinite trajectories from a fixed
time-zero history or from an initial distribution.
-/

open MeasureTheory Finset

namespace ProbabilityTheory

universe u
variable {S : Type u} [MeasurableSpace S]

namespace Kernel

/-- Pull back the Markov transition kernel `κ` along evaluation at the last state of a history
through time `n`, carrying its Markov property explicitly. -/
noncomputable def markovComapLast (κ : Kernel S S) (_hκ : IsMarkovKernel κ) (n : ℕ) :
    Kernel (Iic n → S) S :=
  comap_last κ n

/-- At a history `x` through time `n`, the pulled-back kernel gives the transition law from the
state of `x` at time `n`. -/
@[simp]
theorem markovComapLast_apply (κ : Kernel S S) (hκ : IsMarkovKernel κ) (n : ℕ)
    (x : Iic n → S) :
    markovComapLast κ hκ n x = κ (x ⟨n, mem_Iic.2 le_rfl⟩) :=
  rfl

@[simp]
private theorem measurable_markovComapLast_iff
    (κ : Kernel S S) (hκ : IsMarkovKernel κ) (n : ℕ) :
    Measurable (markovComapLast κ hκ n : (Iic n → S) → Measure S) ↔
      Measurable (κ ∘ fun x : Iic n → S => x ⟨n, mem_Iic.2 le_rfl⟩) :=
  Iff.rfl

/-- Pulling a Markov kernel back to the last state of a history preserves the Markov property. -/
instance instIsMarkovKernelMarkovComapLast
    (κ : Kernel S S) (hκ : IsMarkovKernel κ) (n : ℕ) :
    IsMarkovKernel (markovComapLast κ hκ n) :=
  ⟨fun x => by
    rw [markovComapLast_apply]
    exact hκ.isProbabilityMeasure _⟩

open scoped ProbabilityTheory in
/-- For a homogeneous Markov transition kernel, the last-coordinate marginal of a partial
trajectory from time `n` to time `m` is the `(m - n)`-step transition law from the state
at time `n`. -/
theorem partialTraj_map_last_eq_iter (κ : Kernel S S) (hκ : IsMarkovKernel κ)
    {n m : ℕ} (hnm : n ≤ m) :
    (partialTraj (X := fun _ ↦ S) (markovComapLast κ hκ) n m).map
      (fun x ↦ x ⟨m, mem_Iic.2 le_rfl⟩) = (κ.iter (m - n)).comap_last n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [partialTraj_self, Nat.sub_self, iter, Kernel.id_map (measurable_pi_apply _)]
    rfl
  | succ m hnm ih =>
    have hlast : Measurable (fun x : Iic m → S ↦ x ⟨m, mem_Iic.2 le_rfl⟩) :=
      measurable_pi_apply _
    have hstep :
        markovComapLast κ hκ m ∘ₖ partialTraj (X := fun _ ↦ S) (markovComapLast κ hκ) n m =
          κ ∘ₖ (partialTraj (X := fun _ ↦ S) (markovComapLast κ hκ) n m).map
            (fun x ↦ x ⟨m, mem_Iic.2 le_rfl⟩) :=
      (Kernel.comp_map _ κ hlast).symm
    rw [← partialTraj_comp_partialTraj hnm (Nat.le_succ m), Kernel.map_comp,
      map_partialTraj_succ_self, hstep, ih]
    have htime : m + 1 - n = 1 + (m - n) := by omega
    rw [htime, ← iter_comp]
    have hone : κ.iter 1 = κ := by simp [iter]
    rw [hone]
    ext1 x
    simp only [comap_last_apply, Kernel.comp_apply]

end Kernel

namespace MarkovChain

open Kernel

/-- The constant family of state spaces of a homogeneous chain, indexed by time. -/
abbrev X (S : Type u) : ℕ → Type u := fun _ => S

/-- The stage kernels of `M` evaluated on finite histories, using the transition law from each
history's last state. -/
noncomputable abbrev expand_kernel (M : HomMarkovChainSpec S) :
    ∀ n : ℕ, Kernel (Iic n → S) S :=
  markovComapLast M.kernel M.markov_kernel

/-- The probability law of infinite trajectories of `M` extending the time-zero history `x₀`. -/
noncomputable def traj_prob₀ (M : HomMarkovChainSpec S) (x₀ : Iic 0 → S) :
    ProbabilityMeasure (ℕ → S) :=
  ⟨traj (X := X S) (expand_kernel M) 0 x₀, inferInstance⟩

/-- The underlying measure of the law extending `x₀` is the Ionescu–Tulcea trajectory kernel
evaluated at `x₀`. -/
theorem traj_prob₀_toMeasure (M : HomMarkovChainSpec S) (x₀ : Iic 0 → S) :
    (traj_prob₀ M x₀ : Measure (ℕ → S)) = traj (X := X S) (expand_kernel M) 0 x₀ :=
  rfl

/-- The probability law of infinite trajectories of `M` with time zero sampled from `M.init`. -/
noncomputable def traj_prob
    (M : HomMarkovChainSpec S) : ProbabilityMeasure (ℕ → S) := by
  let κ := traj (X := X S) (expand_kernel M) 0
  let f : S → (Iic 0 → S) := fun s _ => s
  let init := M.init.map f
  refine ⟨init.1.bind κ, ⟨?_⟩⟩
  exact (Measure.comp_apply_univ (κ := κ)).trans init.prop.measure_univ

/-- The underlying measure of the trajectory law with initial distribution `M.init` is the
Ionescu–Tulcea measure for the expanded stage kernels of `M`. -/
theorem traj_prob_toMeasure (M : HomMarkovChainSpec S) :
    (traj_prob M : Measure (ℕ → S)) =
      Kernel.trajMeasure (X := X S) (M.init : Measure S) (expand_kernel M) := by
  have h : (⇑(MeasurableEquiv.piUnique (fun _ : Iic 0 => S)).symm : S → Iic 0 → S) =
      fun s _ => s := rfl
  rw [Kernel.trajMeasure, h]
  rfl

end MarkovChain

end ProbabilityTheory
