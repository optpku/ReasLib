/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import ReasLib.Probability.Kernel.SubMarkov
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Finite and infinite trajectory laws

An initial law and history-dependent transition kernels give finite trajectory
laws by iterating the kernels. The module identifies these laws with the
prefix marginals of the Ionescu–Tulcea measure and computes its cylinder masses.
For Markov kernels and a probability initial law, these marginals determine a
unique probability measure on trajectories. For sub-Markov kernels, the finite
prefix and tail kernels remain sub-Markov.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 14.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

open Finset MeasureTheory MeasurableEquiv Preorder ProbabilityTheory

universe u

namespace ProbabilityTheory.Kernel

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]

/-- The marginal of the trajectory measure on coordinates `0` through `n` is the law obtained
by transporting the initial measure `μ₀` to the time-zero history and iterating the successive
Markov kernels `κ i` through time `n`. -/
theorem trajMeasure_map_frestrictLe (μ₀ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (trajMeasure μ₀ κ).map (frestrictLe n) =
      partialTraj κ 0 n ∘ₘ μ₀.map (piUnique (fun i : Iic 0 ↦ X i)).symm := by
  rw [trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe n), traj_map_frestrictLe]

/-- The finite tail kernel sends a time-zero state to the law of coordinates `1` through `n`
under the successive kernels `κ`. -/
@[expose] noncomputable def partialTrajTail
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (n : ℕ) :
    Kernel (X 0) (Π i : Ioc 0 n, X i) :=
  Kernel.comap ((partialTraj κ 0 n).map (restrict₂ Ioc_subset_Iic_self))
    (piUnique (fun i : Iic 0 ↦ X i)).symm
    (piUnique (fun i : Iic 0 ↦ X i)).symm.measurable

/-- The tail kernel identifies a time-zero state with its singleton history and projects the
resulting partial trajectory to coordinates `1` through `n`. -/
theorem partialTrajTail_eq
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (n : ℕ) :
    partialTrajTail κ n =
      Kernel.comap ((partialTraj κ 0 n).map (restrict₂ Ioc_subset_Iic_self))
        (piUnique (fun i : Iic 0 ↦ X i)).symm
        (piUnique (fun i : Iic 0 ↦ X i)).symm.measurable := rfl

/-- The finite trajectory measure on coordinates `0` through `n` starts with the measure
`μ` at time zero and iterates the successive kernels `κ`. -/
@[expose] noncomputable def finiteTrajectoryMeasure (μ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (n : ℕ) :
    Measure (Π i : Iic n, X i) :=
  partialTraj κ 0 n ∘ₘ μ.map (piUnique (fun i : Iic 0 ↦ X i)).symm

/-- The finite trajectory measure composes the partial trajectory kernel with the pushforward
of `μ` to the singleton time-zero history. -/
theorem finiteTrajectoryMeasure_eq (μ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (n : ℕ) :
    finiteTrajectoryMeasure μ κ n =
      partialTraj κ 0 n ∘ₘ μ.map (piUnique (fun i : Iic 0 ↦ X i)).symm := rfl

/-- If every stage kernel `κ n` is sub-Markov, the partial trajectory kernel from histories
through time `a` to histories through time `b` is sub-Markov. -/
theorem isSubMarkovKernel_partialTraj
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    (hκ : ∀ n, IsSubMarkovKernel (κ n)) (a b : ℕ) :
    IsSubMarkovKernel (partialTraj κ a b) := by
  obtain hab | hba := le_total a b
  · -- At each successor, extend the history by a sub-Markov kernel and reindex the product.
    induction b, hab using Nat.le_induction with
    | base =>
        rw [partialTraj_self]
        exact isSubMarkovKernel_of_isMarkovKernel Kernel.id
    | succ k hak hk =>
        rw [partialTraj_succ_of_le hak]
        exact IsSubMarkovKernel.map
          (IsSubMarkovKernel.comp
            (IsSubMarkovKernel.id_prod
              (IsSubMarkovKernel.map (hκ k) (piSingleton k).measurable)) hk)
          measurable_IicProdIoc
  · rw [partialTraj_le hba]
    exact isSubMarkovKernel_of_isMarkovKernel _

/-- With substochastic stage kernels, forgetting time zero and identifying the input
history with its time-zero state gives a substochastic tail kernel. -/
theorem isSubMarkovKernel_partialTrajTail
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    (hκ : ∀ n, IsSubMarkovKernel (κ n)) (n : ℕ) :
    IsSubMarkovKernel (partialTrajTail κ n) := by
  rw [partialTrajTail_eq]
  exact IsSubMarkovKernel.comap
    (IsSubMarkovKernel.map (isSubMarkovKernel_partialTraj κ hκ 0 n)
      (measurable_restrict₂ Ioc_subset_Iic_self))
    (piUnique (fun i : Iic 0 ↦ X i)).symm.measurable

/-- With stochastic stage kernels, forgetting time zero and identifying the input history
with its time-zero state gives a stochastic tail kernel. -/
instance isMarkovKernel_partialTrajTail
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : IsMarkovKernel (partialTrajTail κ n) := by
  rw [partialTrajTail_eq]
  let f : (Π i : Iic n, X i) → Π i : Ioc 0 n, X i := restrict₂ Ioc_subset_Iic_self
  have hf : Measurable f := measurable_restrict₂ Ioc_subset_Iic_self
  have := IsMarkovKernel.map (partialTraj κ 0 n) hf
  exact IsMarkovKernel.comap ((partialTraj κ 0 n).map f)
    (piUnique (fun i : Iic 0 ↦ X i)).symm.measurable

/-- The finite trajectory measure on coordinates `0` through `n` is finite when the initial
measure is finite and all stage kernels are substochastic. -/
theorem isFiniteMeasure_finiteTrajectoryMeasure (μ : Measure (X 0)) [IsFiniteMeasure μ]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    (hκ : ∀ n, IsSubMarkovKernel (κ n)) (n : ℕ) :
    IsFiniteMeasure (finiteTrajectoryMeasure μ κ n) := by
  let e : X 0 ≃ᵐ Π i : Iic 0, X i := (piUnique (fun i : Iic 0 ↦ X i)).symm
  let μ₀ : Measure (Π i : Iic 0, X i) := μ.map e
  change IsFiniteMeasure (partialTraj κ 0 n ∘ₘ μ₀)
  -- Compose the transported finite initial law with the uniformly finite trajectory kernel.
  have : IsFiniteMeasure μ₀ := μ.isFiniteMeasure_map e
  have := (isSubMarkovKernel_partialTraj κ hκ 0 n).isFiniteKernel
  rw [← Measure.snd_compProd μ₀ (partialTraj κ 0 n)]
  infer_instance

/-- The finite trajectory measure on coordinates `0` through `n` is a probability measure
when the initial measure is a probability measure and all stage kernels are stochastic. -/
instance isProbabilityMeasure_finiteTrajectoryMeasure (μ : Measure (X 0)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (finiteTrajectoryMeasure μ κ n) := by
  let e : X 0 ≃ᵐ Π i : Iic 0, X i := (piUnique (fun i : Iic 0 ↦ X i)).symm
  let μ₀ : Measure (Π i : Iic 0, X i) := μ.map e
  change IsProbabilityMeasure (partialTraj κ 0 n ∘ₘ μ₀)
  -- The time-zero pushforward has mass one, which a Markov kernel preserves.
  have hμ₀ : IsProbabilityMeasure μ₀ :=
    Measure.isProbabilityMeasure_map (μ := μ) e.measurable.aemeasurable
  exact ⟨(Measure.comp_apply_univ (κ := partialTraj κ 0 n)).trans hμ₀.measure_univ⟩

/-- An initial probability measure `μ₀` and history-dependent Markov kernels `κ n`
determine a unique probability measure on the infinite trajectory space whose prefix
marginals are obtained by transporting `μ₀` to the time-zero history and iterating the
kernels. The Ionescu–Tulcea trajectory measure has these marginals, and uniqueness
follows from uniqueness of the projective limit of the induced finite-dimensional laws. -/
theorem existsUnique_probabilityMeasure_map_frestrictLe
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃! μ : Measure (Π n, X n),
      IsProbabilityMeasure μ ∧
        ∀ n : ℕ,
          μ.map (frestrictLe n) =
            partialTraj κ 0 n ∘ₘ μ₀.map (piUnique (fun i : Iic 0 ↦ X i)).symm := by
  have hμfin (a b : ℕ) (hab : a ≤ b) :
      (finiteTrajectoryMeasure μ₀ κ b).map (frestrictLe₂ hab) =
        finiteTrajectoryMeasure μ₀ κ a := by
    rw [finiteTrajectoryMeasure_eq μ₀ κ b, finiteTrajectoryMeasure_eq μ₀ κ a,
      Measure.map_comp _ _ (measurable_frestrictLe₂ hab), partialTraj_map_frestrictLe₂ 0 hab]
  have hP := isProjectiveMeasureFamily_inducedFamily (finiteTrajectoryMeasure μ₀ κ) hμfin
  have hlimit {ν : Measure (Π n, X n)}
      (hν : ∀ n : ℕ, ν.map (frestrictLe n) =
        partialTraj κ 0 n ∘ₘ μ₀.map (piUnique (fun i : Iic 0 ↦ X i)).symm) :
      IsProjectiveLimit ν (inducedFamily (finiteTrajectoryMeasure μ₀ κ)) := by
    refine (isProjectiveLimit_nat_iff hP ν).2 fun n ↦ ?_
    rw [inducedFamily_Iic, finiteTrajectoryMeasure_eq]
    exact hν n
  refine ⟨trajMeasure μ₀ κ, ⟨inferInstance, trajMeasure_map_frestrictLe μ₀ κ⟩, ?_⟩
  rintro ν ⟨_, hν⟩
  exact IsProjectiveLimit.unique (hlimit hν) (hlimit (trajMeasure_map_frestrictLe μ₀ κ))

/-- With initial probability measure `μ₀` and history-dependent Markov kernels `κ n`,
the Ionescu–Tulcea trajectory measure of a cylinder over a measurable set `s` on
coordinates `0` through `n` equals the iterated finite-dimensional law of `s`. -/
theorem trajMeasure_apply_cylinder
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) {s : Set (Π i : Iic n, X i)} (hs : MeasurableSet s) :
    trajMeasure μ₀ κ (cylinder (Iic n) s) =
      (partialTraj κ 0 n ∘ₘ μ₀.map (piUnique (fun i : Iic 0 ↦ X i)).symm) s := by
  change trajMeasure μ₀ κ (frestrictLe n ⁻¹' s) = _
  rw [← trajMeasure_map_frestrictLe μ₀ κ n, Measure.map_apply (measurable_frestrictLe n) hs]

end ProbabilityTheory.Kernel
