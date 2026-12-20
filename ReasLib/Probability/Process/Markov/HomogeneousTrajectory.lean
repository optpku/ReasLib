/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.FiniteDimensional
public import ReasLib.Probability.Kernel.Trajectory
public import ReasLib.Probability.Process.Stationary
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Invariance

import ReasLib.MeasureTheory.MeasurableSpace.Pi

/-!
# Stationarity of homogeneous Markov trajectories

Dropping the initial coordinate from a finite Markov history gives the
shorter history law restarted from the time-one state. For an invariant
initial probability measure, the time-one law equals the initial law.
The resulting finite-dimensional identities show that the full trajectory
measure is invariant under the one-sided shift and that its coordinate
process is stationary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Finset MeasureTheory MeasurableEquiv Preorder
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E]

/-- `dropFirstPrefix n` forgets the time-`0` coordinate of a history on
`Iic (n + 1)`, reindexing the remaining coordinates as a history on `Iic n`. -/
@[expose] def dropFirstPrefix (n : ℕ) : (Π _ : Iic (n + 1), E) → Π _ : Iic n, E :=
  fun x j ↦ x ⟨j.1 + 1, mem_Iic.2 (Nat.succ_le_succ (mem_Iic.1 j.2))⟩

/-- `dropFirstPrefix` is measurable because each output coordinate is a
coordinate projection on the longer prefix space. -/
@[fun_prop] theorem measurable_dropFirstPrefix (n : ℕ) :
    Measurable (dropFirstPrefix (E := E) n) := by
  -- Proof comment: product measurability reduces to measurability of each shifted coordinate.
  refine Measurable.of_eval fun i ↦ ?_
  simpa [dropFirstPrefix] using
    (measurable_pi_apply
      (⟨i.1 + 1, mem_Iic.2 (Nat.succ_le_succ (mem_Iic.1 i.2))⟩ : Iic (n + 1)))

/-- Restricting a shifted path to times `≤ n` is the same as first
restricting to times `≤ n + 1` and then dropping the initial coordinate. -/
theorem dropFirstPrefix_frestrictLe_succ (n : ℕ) (x : ℕ → E) :
    dropFirstPrefix (E := E) n (frestrictLe (n + 1) x) = frestrictLe n (Stream'.tail x) := by
  -- Proof comment: both sides evaluate to the coordinate `x (i + 1)` at each index `i ≤ n`.
  ext i
  rfl

/-- Restricting the shifted path is the same as dropping the initial
coordinate after restricting the original path one step further. -/
private theorem frestrictLe_tail_eq_dropFirstPrefix_comp
    (n : ℕ) :
    (frestrictLe n : (ℕ → E) → Π _ : Iic n, E) ∘ (fun (x : ℕ → E) t ↦ Stream'.tail x t) =
      dropFirstPrefix (E := E) n ∘ frestrictLe (n + 1) := by
  -- Proof comment: this is the function-level packaging of
  -- `dropFirstPrefix_frestrictLe_succ` for later `Measure.map_map` rewrites.
  funext x
  exact (dropFirstPrefix_frestrictLe_succ (E := E) n x).symm

/-- Repack the last state of a one-step history as the unique
length-zero history. -/
private def lastStateAsHistory : (Π _ : Iic 1, E) → Π _ : Iic 0, E :=
  fun x _ ↦ x ⟨1, mem_Iic.2 le_rfl⟩

/-- `lastStateAsHistory` is measurable because each output coordinate is
the terminal coordinate projection on `Iic 1`. -/
@[fun_prop] private theorem measurable_lastStateAsHistory :
    Measurable (lastStateAsHistory (E := E)) := by
  -- Proof comment: the codomain is a singleton product, so measurability reduces to the last
  -- coordinate projection.
  refine Measurable.of_eval fun i ↦ ?_
  simpa [lastStateAsHistory] using
    (measurable_pi_apply (⟨1, mem_Iic.2 le_rfl⟩ : Iic 1))

/-- On one-step histories, dropping the initial coordinate is exactly the
same as repacking the terminal state as the unique length-zero history. -/
private theorem dropFirstPrefix_zero_eq_lastStateAsHistory :
    dropFirstPrefix (E := E) 0 = lastStateAsHistory (E := E) := by
  -- Proof comment: both maps send a one-step history to its time-`1` coordinate.
  ext x i
  rcases i with ⟨i, hi⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (mem_Iic.1 hi)
  subst hi0
  rfl

/-- Repacking the terminal state of a one-step history is the same as
evaluating that terminal state and then packaging it as the unique length-zero history. -/
private theorem lastStateAsHistory_eq_piUniqueSymm_comp :
    lastStateAsHistory (E := E) =
      (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm ∘
        (fun x : Π _ : Iic 1, E ↦ x ⟨1, mem_Iic.2 le_rfl⟩) := by
  -- Proof comment: both sides produce the unique zero-length history whose sole coordinate is the
  -- last state of the one-step history.
  funext x
  ext i
  simp [lastStateAsHistory, MeasurableEquiv.piUnique]

/-- The homogeneous trajectory kernel reads only the last state of
a finite history before applying `κ`. -/
@[expose] def homogeneousTrajectoryKernel (κ : Kernel E E) (n : ℕ) : Kernel (Π _ : Iic n, E) E :=
  comap κ (fun x : Π _ : Iic n, E ↦ x ⟨n, mem_Iic.2 le_rfl⟩) (by fun_prop)

/-- At each history, the stage kernel is the transition measure at its terminal state. -/
@[simp] theorem homogeneousTrajectoryKernel_apply
    (κ : Kernel E E) (n : ℕ) (x : Π _ : Iic n, E) :
    homogeneousTrajectoryKernel κ n x = κ (x ⟨n, mem_Iic.2 le_rfl⟩) :=
  Kernel.comap_apply _ _ _

/-- A Markov transition kernel gives a Markov kernel at every history stage. -/
instance isMarkovKernel_homogeneousTrajectoryKernel (κ : Kernel E E) [IsMarkovKernel κ]
    (n : ℕ) : IsMarkovKernel (homogeneousTrajectoryKernel κ n) :=
  IsMarkovKernel.comap κ _

/-- After gluing a prefix history with a one-point tail, applying
`historySuccEquiv` recovers the prefix together with the terminal state. -/
@[simp] private theorem historySuccEquiv_apply_IicProdIoc
    (n : ℕ) (z : (Π _ : Iic n, E) × (Π _ : Ioc n (n + 1), E)) :
    historySuccEquiv (E := E) n
        (_root_.IicProdIoc (X := fun _ : ℕ ↦ E) n (n + 1) z) =
      Prod.map id (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n).symm z := by
  -- Proof comment: `historySuccEquiv` splits the glued successor history back into its stored
  -- prefix restriction and unique terminal coordinate.
  rcases z with ⟨z₁, z₂⟩
  ext i
  · simpa [historySuccEquiv_apply] using
      congrFun
        (congrFun
          (frestrictLe₂_comp_IicProdIoc (X := fun _ : ℕ ↦ E) (hab := Nat.le_succ n))
          (z₁, z₂))
        i
  · simp [historySuccEquiv_apply, _root_.IicProdIoc_def, MeasurableEquiv.piSingleton]

/-- The inverse of `historySuccEquiv` glues a prefix history and a final
state back into the corresponding successor history. -/
@[simp] private theorem historySuccEquiv_symm_apply
    (n : ℕ) (z : (Π _ : Iic n, E) × E) :
    (historySuccEquiv (E := E) n).symm z =
      _root_.IicProdIoc (X := fun _ : ℕ ↦ E) n (n + 1)
        (z.1, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n z.2) := by
  apply (historySuccEquiv (E := E) n).injective
  rw [MeasurableEquiv.apply_symm_apply, historySuccEquiv_apply_IicProdIoc]
  rcases z with ⟨history, state⟩
  simp

/-- Splitting a glued history extracts the stored prefix and evaluates its singleton tail. -/
private theorem historySuccEquiv_comp_IicProdIoc
    (n : ℕ) :
    historySuccEquiv (E := E) n ∘
        _root_.IicProdIoc (X := fun _ : ℕ ↦ E) n (n + 1) =
      Prod.map id (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n).symm := by
  -- Proof comment: the previous pointwise lemma is exactly the composed-map normal form needed
  -- when rewriting mapped successor-history kernels.
  funext z
  simpa using historySuccEquiv_apply_IicProdIoc (E := E) n z

/-- Dropping time `0` from a successor history and then splitting by
`historySuccEquiv` is the same as first splitting and then dropping time `0` from the prefix
component. -/
@[simp] theorem historySuccEquiv_apply_dropFirstPrefix
    (n : ℕ) (z : Π _ : Iic (n + 2), E) :
    historySuccEquiv (E := E) n (dropFirstPrefix (E := E) (n + 1) z) =
      Prod.map (dropFirstPrefix (E := E) n) id (historySuccEquiv (E := E) (n + 1) z) := by
  -- Proof comment: both sides remember the dropped prefix and the terminal coordinate of `z`.
  ext i <;> simp [historySuccEquiv_apply, dropFirstPrefix]

/-- `dropFirstPrefix` is conjugate to the product map that drops time `0`
from the prefix component under `historySuccEquiv`. -/
private theorem dropFirstPrefix_eq_historySuccEquiv_comp
    (n : ℕ) :
    dropFirstPrefix (E := E) (n + 1) =
      (historySuccEquiv (E := E) n).symm ∘
        Prod.map (dropFirstPrefix (E := E) n) id ∘
        historySuccEquiv (E := E) (n + 1) := by
  -- Proof comment: apply `historySuccEquiv` to both sides and use the previous componentwise
  -- description after dropping the first coordinate.
  funext z
  ext i
  by_cases hi : i.1 ≤ n
  · simp [Function.comp, historySuccEquiv_symm_apply, _root_.IicProdIoc_def, dropFirstPrefix,
      MeasurableEquiv.piSingleton, hi]
  · simp [Function.comp, historySuccEquiv_symm_apply, _root_.IicProdIoc_def, dropFirstPrefix,
      MeasurableEquiv.piSingleton, hi]
    have hi_eq : i.1 = n + 1 := by
      exact le_antisymm (mem_Iic.1 i.2) (Nat.succ_le_of_lt (lt_of_not_ge hi))
    simpa [hi_eq]

/-- The homogeneous kernel at stage `n + 1` is obtained from the stage-`n`
kernel by forgetting the initial coordinate of the history. -/
theorem homogeneousTrajectoryKernel_comap_dropFirstPrefix
    (κ : Kernel E E) (n : ℕ) :
    homogeneousTrajectoryKernel (E := E) κ (n + 1) =
      (homogeneousTrajectoryKernel (E := E) κ n).comap
        (dropFirstPrefix (E := E) n) (measurable_dropFirstPrefix (E := E) n) := by
  -- Proof comment: both kernels evaluate `κ` at the same terminal state of the history.
  ext x s hs
  simp [homogeneousTrajectoryKernel, dropFirstPrefix]

/-- Under `historySuccEquiv`, a one-step homogeneous partial trajectory
splits as the current history together with the next-state kernel. -/
theorem partialTraj_succ_self_map_historySuccEquiv
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    ((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) n (n + 1)).map
      (historySuccEquiv (E := E) n)) =
      Kernel.id ×ₖ homogeneousTrajectoryKernel (E := E) κ n := by
  -- Proof comment: rewrite the one-step partial trajectory by `partialTraj_succ_self`, then
  -- collapse the singleton tail coordinate through `historySuccEquiv`.
  rw [ProbabilityTheory.Kernel.partialTraj_succ_self
    (X := fun _ : ℕ ↦ E) (κ := homogeneousTrajectoryKernel (E := E) κ) n]
  rw [← Kernel.map_comp_right
    (κ := Kernel.id ×ₖ
      ((homogeneousTrajectoryKernel (E := E) κ n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n)))
    (f := _root_.IicProdIoc (X := fun _ : ℕ ↦ E) n (n + 1))
    (g := historySuccEquiv (E := E) n) measurable_IicProdIoc (by fun_prop)]
  rw [historySuccEquiv_comp_IicProdIoc]
  rw [← Kernel.map_prod_map _ _ measurable_id
    (MeasurableEquiv.symm (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n)).measurable]
  rw [Kernel.map_id]
  rw [← Kernel.map_comp_right
    (κ := homogeneousTrajectoryKernel (E := E) κ n)
    (f := MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n)
    (g := (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n).symm)
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n).measurable
    (MeasurableEquiv.symm (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) n)).measurable]
  simpa using (Kernel.map_id (homogeneousTrajectoryKernel (E := E) κ n))

/-- Mapping the product split back through
`historySuccEquiv.symm` reconstructs the one-step homogeneous partial trajectory. -/
private theorem idProd_map_historySuccEquiv_symm
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    ((Kernel.id ×ₖ homogeneousTrajectoryKernel (E := E) κ n).map
      (historySuccEquiv (E := E) n).symm) =
      partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) n (n + 1) := by
  -- Proof comment: invert the previous measurable-equivalence pushforward.
  exact
    ((Kernel.map_apply_eq_iff_map_symm_apply_eq
      (κ := partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) n (n + 1))
      (f := historySuccEquiv (E := E) n)
      (η := Kernel.id ×ₖ homogeneousTrajectoryKernel (E := E) κ n)).1
      (partialTraj_succ_self_map_historySuccEquiv (E := E) κ n)).symm

/-- Dropping the initial coordinate after one more homogeneous Markov
step is the same as first dropping the initial coordinate of the current prefix and then taking one
homogeneous Markov step from the shortened history. -/
theorem partialTraj_succ_map_dropFirstPrefix
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    (partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) (n + 1)
      (n + 2)).map
      (dropFirstPrefix (E := E) (n + 1)) =
      partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) n (n + 1) ∘ₖ
        Kernel.deterministic (dropFirstPrefix (E := E) n)
          (measurable_dropFirstPrefix (E := E) n) := by
  -- Proof comment: normalize the left-hand side by splitting a successor history into its dropped
  -- prefix and terminal state through `historySuccEquiv`.
  calc
    (partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) (n + 1)
        (n + 2)).map
        (dropFirstPrefix (E := E) (n + 1)) =
      ((((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) (n + 1)
            (n + 2)).map (historySuccEquiv (E := E) (n + 1))).map
          (Prod.map (dropFirstPrefix (E := E) n) id)).map
        (historySuccEquiv (E := E) n).symm) := by
          rw [dropFirstPrefix_eq_historySuccEquiv_comp]
          calc
            (partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) (n + 1)
                (n + 2)).map
                (((historySuccEquiv (E := E) n).symm ∘
                  Prod.map (dropFirstPrefix (E := E) n) id) ∘
                  historySuccEquiv (E := E) (n + 1)) =
              (((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ)
                    (n + 1) (n + 2)).map
                  (historySuccEquiv (E := E) (n + 1))).map
                ((historySuccEquiv (E := E) n).symm ∘
                  Prod.map (dropFirstPrefix (E := E) n) id)) := by
                    simpa [Function.comp] using
                      (Kernel.map_comp_right
                        (κ := partialTraj (X := fun _ : ℕ ↦ E)
                          (homogeneousTrajectoryKernel (E := E) κ) (n + 1) (n + 2))
                        (f := historySuccEquiv (E := E) (n + 1))
                        (g := (historySuccEquiv (E := E) n).symm ∘
                          Prod.map (dropFirstPrefix (E := E) n) id)
                        (MeasurableEquiv.measurable (historySuccEquiv (E := E) (n + 1)))
                        (by fun_prop))
            _ =
              ((((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ)
                    (n + 1) (n + 2)).map
                  (historySuccEquiv (E := E) (n + 1))).map
                (Prod.map (dropFirstPrefix (E := E) n) id)).map
                (historySuccEquiv (E := E) n).symm) := by
                  simpa [Function.comp] using
                    (Kernel.map_comp_right
                      (κ := (partialTraj (X := fun _ : ℕ ↦ E)
                        (homogeneousTrajectoryKernel (E := E) κ) (n + 1) (n + 2)).map
                          (historySuccEquiv (E := E) (n + 1)))
                      (f := Prod.map (dropFirstPrefix (E := E) n) id)
                      (g := (historySuccEquiv (E := E) n).symm)
                      (by fun_prop)
                      (MeasurableEquiv.symm (historySuccEquiv (E := E) n)).measurable)
    _ =
      ((((Kernel.id ×ₖ homogeneousTrajectoryKernel (E := E) κ (n + 1)).map
          (Prod.map (dropFirstPrefix (E := E) n) id)).map
        (historySuccEquiv (E := E) n).symm)) := by
          rw [partialTraj_succ_self_map_historySuccEquiv (E := E) κ (n + 1)]
    _ =
      ((Kernel.deterministic (dropFirstPrefix (E := E) n)
          (measurable_dropFirstPrefix (E := E) n) ×ₖ
        homogeneousTrajectoryKernel (E := E) κ (n + 1)).map
          (historySuccEquiv (E := E) n).symm) := by
            rw [← Kernel.map_prod_map _ _ (measurable_dropFirstPrefix (E := E) n) measurable_id]
            rw [Kernel.id_map (measurable_dropFirstPrefix (E := E) n), Kernel.map_id]
    _ =
      partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) n (n + 1) ∘ₖ
        Kernel.deterministic (dropFirstPrefix (E := E) n)
          (measurable_dropFirstPrefix (E := E) n) := by
            -- Proof comment: rewrite the common normal form back as the deterministic dropped
            -- prefix followed by the shorter homogeneous extension kernel.
            rw [← Kernel.id_comap (measurable_dropFirstPrefix (E := E) n)]
            rw [homogeneousTrajectoryKernel_comap_dropFirstPrefix (E := E) κ n]
            rw [← Kernel.comap_prod]
            rw [← Kernel.comap_map_comm
              (κ := Kernel.id ×ₖ homogeneousTrajectoryKernel (E := E) κ n)
              (f := dropFirstPrefix (E := E) n)
              (g := (historySuccEquiv (E := E) n).symm)
              (measurable_dropFirstPrefix (E := E) n)
              (MeasurableEquiv.symm (historySuccEquiv (E := E) n)).measurable]
            rw [idProd_map_historySuccEquiv_symm (E := E) κ n]
            rw [← Kernel.comp_deterministic_eq_comap]
            rw [Kernel.id_comap (measurable_dropFirstPrefix (E := E) n)]

/-- After dropping the first coordinate of a homogeneous Markov prefix
law, one obtains the restarted homogeneous prefix law driven by the time-`1` initial state. -/
theorem partialTraj_map_dropFirstPrefix_eq_restart
    (κ : Kernel E E) [IsMarkovKernel κ] :
    ∀ n : ℕ,
      (partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) 0 (n + 1)).map
        (dropFirstPrefix (E := E) n) =
        partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel (E := E) κ) 0 n ∘ₖ
          ((homogeneousTrajectoryKernel (E := E) κ 0).map
            (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm)
  | 0 => by
      -- Proof comment: the one-step prefix law maps to the last state, and that last state is
      -- exactly the unique zero-length history after packaging with `piUnique.symm`.
      rw [dropFirstPrefix_zero_eq_lastStateAsHistory]
      rw [lastStateAsHistory_eq_piUniqueSymm_comp]
      rw [Kernel.map_comp_right
        (κ := partialTraj (X := fun _ : ℕ ↦ E)
          (homogeneousTrajectoryKernel (E := E) κ) 0 1)
        (f := fun x : Π _ : Iic 1, E ↦ x ⟨1, mem_Iic.2 le_rfl⟩)
        (g := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm)
        (by fun_prop)
        (MeasurableEquiv.symm (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E))).measurable]
      rw [ProbabilityTheory.Kernel.map_partialTraj_succ_self
        (X := fun _ : ℕ ↦ E) (κ := homogeneousTrajectoryKernel (E := E) κ) 0]
      rw [ProbabilityTheory.Kernel.partialTraj_self (X := fun _ : ℕ ↦ E)
        (κ := homogeneousTrajectoryKernel (E := E) κ) 0]
      rw [Kernel.id_comp]
  | n + 1 => by
      -- Proof comment: split the longer prefix law at time `n + 1`, apply the one-step dropped
      -- prefix bridge, and then insert the induction hypothesis for the shortened prefix.
      rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
        (X := fun _ : ℕ ↦ E) (κ := homogeneousTrajectoryKernel (E := E) κ) (Nat.zero_le (n + 1))]
      rw [Kernel.map_comp]
      rw [partialTraj_succ_map_dropFirstPrefix (E := E) κ n]
      rw [Kernel.comp_assoc]
      rw [Kernel.deterministic_comp_eq_map (measurable_dropFirstPrefix (E := E) n)]
      rw [partialTraj_map_dropFirstPrefix_eq_restart (κ := κ) n]
      rw [← Kernel.comp_assoc]
      rw [ProbabilityTheory.Kernel.partialTraj_comp_partialTraj
        (X := fun _ : ℕ ↦ E) (κ := homogeneousTrajectoryKernel (E := E) κ)
        (Nat.zero_le n) (Nat.le_succ n)]

/-- For any path measure, the prefix marginal after shifting is obtained by dropping
the first coordinate of the next longer prefix marginal. -/
theorem map_tail_map_frestrictLe
    (P : Measure (ℕ → E)) (n : ℕ) :
    ((Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P).map (frestrictLe n)) =
      (P.map (frestrictLe (n + 1))).map (dropFirstPrefix (E := E) n) := by
  -- Proof comment: expand both iterated pushforwards to the corresponding composed map and then
  -- use the already isolated finite-prefix identity for `Stream'.tail`.
  calc
    ((Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P).map (frestrictLe n)) =
      P.map ((frestrictLe n) ∘ (fun (x : ℕ → E) t ↦ Stream'.tail x t)) := by
        simpa [Function.comp] using!
          (Measure.map_map
            (μ := P) (g := frestrictLe n)
            (measurable_frestrictLe n) (Stream'.measurable_tail (α := E)))
    _ = P.map (dropFirstPrefix (E := E) n ∘ frestrictLe (n + 1)) := by
          rw [frestrictLe_tail_eq_dropFirstPrefix_comp (E := E) n]
    _ = (P.map (frestrictLe (n + 1))).map (dropFirstPrefix (E := E) n) := by
          symm
          simpa [Function.comp] using!
            (Measure.map_map
              (μ := P) (f := frestrictLe (n + 1)) (g := dropFirstPrefix (E := E) n)
              (measurable_dropFirstPrefix (E := E) n) (measurable_frestrictLe (n + 1)))

/-- Composing the zero-step homogeneous history kernel with the packaged
initial law recovers the usual one-step pushforward `π.bind κ`. -/
theorem homogeneousTrajectoryKernel_zero_comp_initial
    (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) :
    homogeneousTrajectoryKernel (E := E) κ 0 ∘ₘ
      π.map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm =
      (π.bind κ) := by
  let e : E ≃ᵐ Π _ : Iic 0, E := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm
  -- Proof comment: rewrite the packaged initial law as a deterministic composition, then collapse
  -- the two `comap`s because `e` followed by evaluation at the unique index is the identity.
  rw [← Measure.deterministic_comp_eq_map e.measurable, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  rw [homogeneousTrajectoryKernel]
  rw [← Kernel.comap_comp_right
    (κ := κ)
    (f := e)
    (g := fun x : Π _ : Iic 0, E ↦ x ⟨0, mem_Iic.2 le_rfl⟩)
    e.measurable
    (by fun_prop)]
  have heval :
      ((fun x : Π _ : Iic 0, E ↦ x ⟨0, mem_Iic.2 le_rfl⟩) ∘ e) = id := by
    funext x
    simp [e]
  simpa [heval] using (rfl : (Kernel.comap κ id measurable_id : Kernel E E) ∘ₘ π = κ ∘ₘ π)

/-- Packaging the one-step pushed-forward initial law as the unique
zero-length history commutes with the zero-step homogeneous history kernel. -/
private theorem map_homogeneousTrajectoryKernel_zero_comp_initial
    (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) :
    ((homogeneousTrajectoryKernel (E := E) κ 0).map
      (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm) ∘ₘ
        π.map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm =
      (π.bind κ).map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm := by
  -- Proof comment: move the final packaging map across the measure-kernel composition and then
  -- reuse the zero-step normalization.
  rw [← Measure.map_comp
    (μ := π.map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm)
    (κ := homogeneousTrajectoryKernel (E := E) κ 0)
    (f := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm)
    (by fun_prop)]
  rw [homogeneousTrajectoryKernel_zero_comp_initial (E := E) κ π]

-- Proof sketch: `Kernel.trajMeasure` builds the canonical path law of the homogeneous Markov
-- chain started from `π`. Since `π` is invariant under `κ`, every time shift of the coordinate
-- process has the same finite-dimensional distributions as the original one.
/-- The homogeneous trajectory measure started from an invariant probability law is
preserved by the one-sided shift. -/
theorem trajMeasure_map_tail_eq_self_of_invariant
    (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E)
    (hπ : Invariant κ (π : Measure E)) :
    Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t)
      (trajMeasure
        (π : Measure E)
        (homogeneousTrajectoryKernel κ)) =
      trajMeasure
        (π : Measure E)
        (homogeneousTrajectoryKernel κ) := by
  let P : Measure (ℕ → E) := trajMeasure (π : Measure E) (homogeneousTrajectoryKernel κ)
  let μinit : Measure (Π _ : Iic 0, E) :=
    (π : Measure E).map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm
  have hPprob' :
      IsProbabilityMeasure
        (trajMeasure (X := fun _ : ℕ ↦ E) (π : Measure E) (homogeneousTrajectoryKernel κ)) := by
    infer_instance
  have hPprob : IsProbabilityMeasure P := by
    simpa [P] using! hPprob'
  have hP :
      IsProbabilityMeasure P ∧
        ∀ n : ℕ,
          P.map (frestrictLe n) =
            partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₘ μinit := by
    refine ⟨hPprob, ?_⟩
    intro n
    exact
      (ProbabilityTheory.Kernel.trajMeasure_map_frestrictLe
        (X := fun _ : ℕ ↦ E) (μ₀ := (π : Measure E)) (κ := homogeneousTrajectoryKernel κ) n)
  have hshiftInit :
      ((homogeneousTrajectoryKernel κ 0).map
        (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm) ∘ₘ μinit =
        ((π : Measure E).bind κ).map
          (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm := by
    -- Proof comment: the first dropped coordinate restarts the chain from the time-`1`
    -- distribution, which is exactly `π.bind κ`.
    exact
      map_homogeneousTrajectoryKernel_zero_comp_initial
        (E := E) κ (π : Measure E)
  have hshift :
      IsProbabilityMeasure (Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P) ∧
        ∀ n : ℕ,
          (Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P).map (frestrictLe n) =
            partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₘ μinit := by
    refine ⟨Measure.isProbabilityMeasure_map (Stream'.measurable_tail (α := E)).aemeasurable, ?_⟩
    intro n
    have hrestart :
        ((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 (n + 1)).map
          (dropFirstPrefix (E := E) n)) =
          partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₖ
            ((homogeneousTrajectoryKernel κ 0).map
              (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm) := by
      exact partialTraj_map_dropFirstPrefix_eq_restart (E := E) (κ := κ) n
    -- Proof comment: compare the shifted and unshifted path laws on every finite prefix, rewrite
    -- the shifted prefix as a dropped longer prefix, then collapse the restarted initial law by
    -- invariance of `π`.
    calc
      (Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P).map (frestrictLe n) =
        (P.map (frestrictLe (n + 1))).map (dropFirstPrefix (E := E) n) := by
          exact map_tail_map_frestrictLe (E := E) P n
      _ =
        ((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 (n + 1) ∘ₘ μinit)).map
          (dropFirstPrefix (E := E) n) := by
            rw [hP.2 (n + 1)]
      _ =
        ((partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 (n + 1)).map
          (dropFirstPrefix (E := E) n)) ∘ₘ μinit := by
            rw [Measure.map_comp _ _ (measurable_dropFirstPrefix (E := E) n)]
      _ =
        (partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₖ
          ((homogeneousTrajectoryKernel κ 0).map
            (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm)) ∘ₘ μinit := by
            rw [hrestart]
      _ =
        partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₘ
          (((homogeneousTrajectoryKernel κ 0).map
            (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm) ∘ₘ μinit) := by
            rw [Measure.comp_assoc]
      _ =
        partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₘ
          (((π : Measure E).bind κ).map
            (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm) := by
              rw [hshiftInit]
      _ =
        partialTraj (X := fun _ : ℕ ↦ E) (homogeneousTrajectoryKernel κ) 0 n ∘ₘ μinit := by
          rw [hπ.def]
  rcases
      ProbabilityTheory.Kernel.existsUnique_probabilityMeasure_map_frestrictLe
        (X := fun _ : ℕ ↦ E) (μ₀ := (π : Measure E)) (κ := homogeneousTrajectoryKernel κ)
    with ⟨μ, hμ, huniq⟩
  -- Proof comment: both the canonical path law and its tail pushforward satisfy the same
  -- finite-dimensional characterization, so uniqueness identifies them.
  have hTailEq : Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P = P := by
    have hshiftEq : Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P = μ := huniq _ hshift
    have hPEq : P = μ := huniq P hP
    exact hshiftEq.trans hPEq.symm
  exact hTailEq

/-- The coordinate process of a homogeneous Markov trajectory started from an invariant
probability law is stationary. -/
theorem isStationaryProcess_trajMeasure_of_invariant
    (κ : Kernel E E) [IsMarkovKernel κ] (π : ProbabilityMeasure E)
    (hπ : Invariant κ (π : Measure E)) :
    IsStationaryProcess
      (fun n x ↦ x n)
      (trajMeasure
        (π : Measure E)
        (homogeneousTrajectoryKernel κ)) := by
  let P : Measure (ℕ → E) :=
    trajMeasure (π : Measure E) (homogeneousTrajectoryKernel κ)
  have htail : Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P = P := by
    -- Proof comment: reduce stationarity to the one-step path-law invariance of the homogeneous
    -- Markov trajectory measure.
    exact trajMeasure_map_tail_eq_self_of_invariant (κ := κ) (π := π) hπ
  -- Proof comment: once the path law is tail-invariant, stationarity of the coordinate process is
  -- the canonical path-space argument.
  change ∀ s,
      IdentDistrib (fun x t ↦ x (s + t)) (fun x t ↦ x t) P P
  intro s
  exact identDistrib_shiftedPath_of_map_tail_eq_self (E := E) P htail s

end ProbabilityTheory.Kernel
