/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
public import ReasLib.Probability.Kernel.Consistency

import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Probability.Kernel.Composition.Lemmas
import ReasLib.Order.Interval.Finset.Nat

/-!
# Finite-dimensional laws from transition kernels

Along a finite increasing chain of times, successive transitions define a
kernel from the starting state to the space of finite histories. An initial
measure then gives the joint law on those histories. For Markov transitions,
forgetting the terminal coordinate gives the law on the prefix. If the
transitions are also consistent, projecting to any increasing subchain that
retains the initial time gives the law on that subchain.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 14 and 17.
-/

set_option backward.isDefEq.respectTransparency false

public section

open Finset MeasureTheory Preorder
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Kernel

universe u v

variable {I : Type u} [Preorder I]
variable {E : Type v} [MeasurableSpace E]

-- These private adapters occur in an exposed construction whose body must reduce after import.
-- Export their bodies under private names to preserve that definitional computation.

set_option backward.privateInPublic true in
/-- Evaluate a finite history at index zero. -/
private def historyHead {n : ℕ} : (Π _ : Finset.Iic n, E) → E :=
  fun x ↦ x ⟨0, mem_Iic.2 (Nat.zero_le n)⟩

set_option backward.privateInPublic true in
/-- Evaluation at index zero is measurable on the finite history space. -/
private theorem measurable_historyHead {n : ℕ} :
    Measurable (historyHead : (Π _ : Finset.Iic n, E) → E) := by
  -- Proof comment: the head of the history tuple is a single coordinate projection.
  unfold historyHead
  exact measurable_pi_apply (⟨0, mem_Iic.2 (Nat.zero_le n)⟩ : Finset.Iic n)

set_option backward.privateInPublic true in
/-- Evaluate a finite history at its terminal index. -/
private def historyLast {n : ℕ} : (Π _ : Finset.Iic n, E) → E :=
  fun x ↦ x ⟨n, mem_Iic.2 le_rfl⟩

set_option backward.privateInPublic true in
/-- Evaluation at the terminal index is measurable on the finite history space. -/
private theorem measurable_historyLast {n : ℕ} :
    Measurable (historyLast : (Π _ : Finset.Iic n, E) → E) := by
  -- Proof comment: the terminal history state is again a coordinate projection.
  unfold historyLast
  exact measurable_pi_apply (⟨n, mem_Iic.2 le_rfl⟩ : Finset.Iic n)

set_option backward.privateInPublic true in
/-- Embed a state into the history space with one coordinate. -/
private def initialHistory : E → Π _ : Finset.Iic 0, E :=
  fun x _ ↦ x

set_option backward.privateInPublic true in
/-- The map from a state to its one-coordinate history is measurable. -/
private theorem measurable_initialHistory :
    Measurable (initialHistory : E → Π _ : Finset.Iic 0, E) := by
  -- Proof comment: on the singleton index type, the initial history map is coordinatewise `id`.
  unfold initialHistory
  exact Measurable.of_eval fun _ ↦ measurable_id

set_option backward.privateInPublic true in
/-- Before the terminal index, extend a history using the next transition evaluated at its
last state. At and after the terminal index, return the first state deterministically. -/
private noncomputable def finiteDimensionalHistoryKernels
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    (m : ℕ) → Kernel (Π _ : Finset.Iic m, E) E :=
  fun m ↦
    if hm : m < n then
      Kernel.comap
        (κ (hj (show (⟨m, mem_Iic.2 (Nat.le_of_lt hm)⟩ : Finset.Iic n) <
            ⟨m + 1, mem_Iic.2 (Nat.succ_le_of_lt hm)⟩ from Nat.lt_succ_self m)))
        historyLast measurable_historyLast
    else
      Kernel.deterministic historyHead measurable_historyHead

-- The exposed construction must retain its private history adapters and reduce across imports.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The finite-dimensional kernel attached to the ordered chain of kernels picked out by `j`,
viewed as a kernel in the initial state. It uses `Kernel.partialTraj`; composing with an initial
measure gives the corresponding finite-dimensional law. -/
@[expose] noncomputable def finiteDimensional
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    Kernel E (Π _ : Finset.Iic n, E) :=
  partialTraj (X := fun _ : ℕ ↦ E) (finiteDimensionalHistoryKernels κ j hj) 0 n ∘ₖ
    Kernel.deterministic initialHistory measurable_initialHistory

/-- The finite-dimensional kernel starts at the singleton history of the input state. At each
step before `n` it applies the next transition to the last state in the history, and the
history family uses the deterministic first coordinate at and after `n`. -/
theorem finiteDimensional_eq_partialTraj
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    finiteDimensional κ j hj =
      partialTraj (X := fun _ : ℕ ↦ E)
        (fun m ↦
          if hm : m < n then
            Kernel.comap
              (κ (hj (show (⟨m, mem_Iic.2 (Nat.le_of_lt hm)⟩ : Finset.Iic n) <
                ⟨m + 1, mem_Iic.2 (Nat.succ_le_of_lt hm)⟩ from Nat.lt_succ_self m)))
              (fun x ↦ x ⟨m, mem_Iic.2 le_rfl⟩)
              (measurable_pi_apply _)
          else
            Kernel.deterministic (fun x ↦ x ⟨0, mem_Iic.2 (Nat.zero_le m)⟩)
              (measurable_pi_apply _)) 0 n ∘ₖ
        Kernel.deterministic (fun x (_ : Finset.Iic 0) ↦ x)
          (Measurable.of_eval fun _ ↦ measurable_id) := by
  unfold finiteDimensional finiteDimensionalHistoryKernels historyLast historyHead initialHistory
  exact Eq.refl _

/-- For a two-point chain, projecting its finite-dimensional kernel to the final coordinate
recovers the transition from the first point to the second, provided that transition is Markov. -/
theorem finiteDimensional_map_last_one
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (j : Π _ : Finset.Iic 1, I) (hj : StrictMono j)
    (hMarkov : IsMarkovKernel (κ (hj (show
      (⟨0, mem_Iic.2 (Nat.zero_le 1)⟩ : Finset.Iic 1) < ⟨1, mem_Iic.2 le_rfl⟩ from
        Nat.lt_succ_self 0)))) :
    (finiteDimensional κ j hj).map (fun z ↦ z ⟨1, mem_Iic.2 le_rfl⟩) =
      κ (hj (show
        (⟨0, mem_Iic.2 (Nat.zero_le 1)⟩ : Finset.Iic 1) < ⟨1, mem_Iic.2 le_rfl⟩ from
          Nat.lt_succ_self 0)) := by
  let step : Kernel E E := κ (hj (show
    (⟨0, mem_Iic.2 (Nat.zero_le 1)⟩ : Finset.Iic 1) < ⟨1, mem_Iic.2 le_rfl⟩ from
      Nat.lt_succ_self 0))
  have hstep : finiteDimensionalHistoryKernels κ j hj 0 =
      Kernel.comap step historyLast measurable_historyLast := by
    simp [finiteDimensionalHistoryKernels, step]
  have hκhist : ∀ m, IsMarkovKernel (finiteDimensionalHistoryKernels κ j hj m) := by
    intro m
    by_cases hm : m < 1
    · have hm0 : m = 0 := by omega
      subst m
      rw [hstep]
      exact @IsMarkovKernel.comap _ _ _ _ _ _ historyLast _ hMarkov measurable_historyLast
    · simp only [finiteDimensionalHistoryKernels, dite_eq_right hm]
      infer_instance
  rw [finiteDimensional, Kernel.map_comp,
    @map_partialTraj_succ_self (fun _ : ℕ ↦ E) _ _ hκhist 0, hstep,
    Kernel.comp_deterministic_eq_comap,
    ← Kernel.comap_comp_right step measurable_initialHistory measurable_historyLast]
  exact Kernel.comap_id step

/-- The finite-dimensional law attached to an initial measure `μ` and the ordered chain of kernels
picked out by `j`, obtained by composing `finiteDimensional` with the initial measure. -/
@[expose]
noncomputable def finiteDimensionalMeasure
    (μ : Measure E) (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    Measure (Π _ : Finset.Iic n, E) :=
  finiteDimensional κ j hj ∘ₘ μ

/-- At level `n = 0`, the finite-dimensional law is just the initial law viewed on the
one-point-history space. -/
theorem finiteDimensionalMeasure_zero
    (μ : Measure E) (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (j : Π _ : Finset.Iic 0, I) (hj : StrictMono j) :
    finiteDimensionalMeasure μ κ j hj =
      μ.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm := by
  have hinitial :
      initialHistory = (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm := by
    funext x i
    simp [initialHistory]
  -- Proof comment: `partialTraj ... 0 0` is the identity kernel, so only the initial-history
  -- pushforward remains.
  rw [finiteDimensionalMeasure, finiteDimensional,
    ← Measure.comp_assoc]
  rw [partialTraj_self, Measure.id_comp]
  rw [Measure.deterministic_comp_eq_map]
  rw [hinitial]

/-- Evaluating the finite-dimensional kernel at `x` recovers the finite-dimensional law with
initial distribution `δ_x`. -/
theorem finiteDimensional_apply
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) (x : E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    finiteDimensional κ j hj x =
      finiteDimensionalMeasure (Measure.dirac x) κ j hj := by
  -- Proof comment: composing a kernel with the Dirac mass at `x` evaluates the kernel at `x`.
  exact (Measure.dirac_bind (finiteDimensional κ j hj).measurable x).symm

private theorem isMarkovKernel_historyPartialTraj
    (κhist : (m : ℕ) → Kernel (Π _ : Finset.Iic m, E) E)
    [h : ∀ m, IsMarkovKernel (κhist m)] (n : ℕ) :
    IsMarkovKernel (partialTraj (X := fun _ : ℕ ↦ E) κhist 0 n) :=
  inferInstance

/-- The finite-dimensional kernel attached to an ordered chain of Markov kernels is itself
Markov. -/
theorem finiteDimensional_isMarkov
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (κ hst)) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    IsMarkovKernel (finiteDimensional κ j hj) := by
  have hκhist : ∀ m, IsMarkovKernel (finiteDimensionalHistoryKernels κ j hj m) := by
    intro m
    unfold finiteDimensionalHistoryKernels
    split_ifs with hm
    · exact @IsMarkovKernel.comap _ _ _ _ _ _ historyLast _ (hMarkov _) measurable_historyLast
    · exact inferInstanceAs (IsMarkovKernel (Kernel.deterministic historyHead measurable_historyHead))
  unfold finiteDimensional
  exact @IsMarkovKernel.comp _ _ _ _ _ _ _
    (isMarkovKernel_historyPartialTraj _ (h := hκhist) n) _ inferInstance

/-- The finite-dimensional kernel is Markov when all its supplied transition kernels are
Markov. -/
instance instIsMarkovKernelFiniteDimensional
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    [hMarkov : ∀ {s t : I} (hst : s < t), IsMarkovKernel (κ hst)] {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    IsMarkovKernel (finiteDimensional κ j hj) :=
  finiteDimensional_isMarkov κ (fun hst ↦ hMarkov hst) j hj

/-- Evaluating a finite-dimensional Markov kernel on a measurable set is measurable in the initial
state. -/
theorem measurable_finiteDimensional_apply
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (_hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (κ hst)) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j)
    {s : Set (Π _ : Finset.Iic n, E)} (hs : MeasurableSet s) :
    Measurable (fun x ↦ finiteDimensional κ j hj x s) := by
  exact Kernel.measurable_coe (finiteDimensional κ j hj) hs

/-- In `Finset.Iic (m + 1)`, the last prefix index is strictly below
the terminal index. -/
private theorem lastIic_lt_succLast (m : ℕ) :
    (⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ : Finset.Iic (m + 1)) <
      ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := by
  -- Proof comment: this is the subtype version of `m < m + 1`.
  simpa using (Nat.lt_succ_self m)

/-- Split a successor history into its prefix and final state. -/
noncomputable def historySuccEquiv (m : ℕ) :
    (Π _ : Finset.Iic (m + 1), E) ≃ᵐ ((Π _ : Finset.Iic m, E) × E) :=
  (MeasurableEquiv.IicProdIoc (X := fun _ : ℕ ↦ E) (Nat.le_succ m)).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m).symm)

/-- `historySuccEquiv` records the prefix restriction and the final
state. -/
@[simp] theorem historySuccEquiv_apply
    (m : ℕ) (z : Π _ : Finset.Iic (m + 1), E) :
    historySuccEquiv (E := E) m z =
      (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ E) (Nat.le_succ m) z,
        z ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩) := by
  rfl

/-- Splitting the canonical `IicProdIoc` glue map recovers the stored
prefix together with the terminal singleton coordinate. -/
@[simp] private theorem succHistoryEquivLocal_apply_IicProdIoc
    (m : ℕ) (z : (Π _ : Finset.Iic m, E) × (Π _ : Finset.Ioc m (m + 1), E)) :
    historySuccEquiv (E := E) m
        (_root_.IicProdIoc (X := fun _ : ℕ ↦ E) m (m + 1) z) =
      Prod.map _root_.id (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m).symm z := by
  -- Proof comment: splitting the glued history recovers the prefix restriction and collapses the
  -- singleton tail coordinate back to the final state.
  rcases z with ⟨z₁, z₂⟩
  apply Prod.ext
  · ext i
    have hi : (i : ℕ) ≤ m := Finset.mem_Iic.mp i.2
    simpa [historySuccEquiv_apply, _root_.IicProdIoc_def,
      MeasurableEquiv.piSingleton, hi] using
      congrFun
        (congrFun
          (frestrictLe₂_comp_IicProdIoc (X := fun _ : ℕ ↦ E) (hab := Nat.le_succ m))
          (z₁, z₂))
        i
  · simp [historySuccEquiv_apply, _root_.IicProdIoc_def, MeasurableEquiv.piSingleton]

/-- Splitting after gluing keeps the prefix and evaluates the singleton tail. -/
private theorem succHistoryEquivLocal_comp_IicProdIoc
    (m : ℕ) :
    historySuccEquiv (E := E) m ∘
        _root_.IicProdIoc (X := fun _ : ℕ ↦ E) m (m + 1) =
      Prod.map _root_.id (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m).symm := by
  -- Proof comment: `historySuccEquiv` first splits the successor history into prefix plus
  -- singleton tail, and then collapses that singleton tail back to the final state.
  funext z
  simpa [Function.comp] using succHistoryEquivLocal_apply_IicProdIoc (E := E) m z

/-- After splitting a positive-length history into its prefix and final
state, the finite-dimensional law factors as the prefix law composed with the final-step kernel. -/
theorem finiteDimensional_map_historySuccEquiv
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {m : ℕ}
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (j : Π _ : Finset.Iic (m + 1), I) (hj : StrictMono j) (x : E) :
    let jPrefix : Π _ : Finset.Iic m, I := fun i ↦
      j ⟨i.1, Finset.mem_Iic.2
        (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩
    let hjPrefix : StrictMono jPrefix := fun i k hik ↦ hj (by simpa using hik)
    let lastPrefix : (Π _ : Finset.Iic m, E) → E := fun z ↦ z ⟨m, Finset.mem_Iic.2 le_rfl⟩
    let hLastIdx :
        (⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ : Finset.Iic (m + 1)) <
          ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := Nat.lt_succ_self m
    let hLast :
        j ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ <
          j ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := hj hLastIdx
    (finiteDimensional K j hj x).map (historySuccEquiv (E := E) m) =
      (finiteDimensional K jPrefix hjPrefix x) ⊗ₘ
        Kernel.comap (K hLast) lastPrefix (measurable_pi_apply _) := by
  let jPrefix : Π _ : Finset.Iic m, I := fun i ↦
    j ⟨i.1, Finset.mem_Iic.2
      (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩
  let hjPrefix : StrictMono jPrefix := fun i k hik ↦ hj (by simpa using hik)
  let lastPrefix : (Π _ : Finset.Iic m, E) → E := fun z ↦ z ⟨m, Finset.mem_Iic.2 le_rfl⟩
  let hLastIdx :
      (⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ : Finset.Iic (m + 1)) <
        ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := lastIic_lt_succLast m
  let hLast :
      j ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ <
        j ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := hj hLastIdx
  let hlastPrefixMeasurable : Measurable lastPrefix := by
    exact measurable_pi_apply (⟨m, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic m)
  let κhist :
      (r : ℕ) → Kernel (Π _ : Finset.Iic r, E) E :=
    finiteDimensionalHistoryKernels K j hj
  let stepKernel : Kernel (Π _ : Finset.Iic m, E) E :=
    Kernel.comap (K hLast) lastPrefix hlastPrefixMeasurable
  let splitKernel :
      Kernel (Π _ : Finset.Iic m, E) ((Π _ : Finset.Iic m, E) × E) :=
    Kernel.id ×ₖ stepKernel
  have hstepKernel :
      κhist m = stepKernel := by
    -- Proof comment: at the terminal prefix index, the history-extension kernel is exactly the
    -- last-step row read from the last prefix coordinate.
    dsimp [κhist, finiteDimensionalHistoryKernels]
    simp [Nat.lt_succ_self, stepKernel, hLast, hLastIdx]
    change Kernel.comap (K hLast) historyLast measurable_historyLast =
      Kernel.comap (K hLast) lastPrefix hlastPrefixMeasurable
    rfl
  have hsplitKernel :
      ((ProbabilityTheory.Kernel.partialTraj
          (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1)).map
          (historySuccEquiv (E := E) m) :
            Kernel (Π _ : Finset.Iic m, E) ((Π _ : Finset.Iic m, E) × E)) =
        splitKernel := by
    -- Local instance justification (proof-local temporary data): The terminal transition is Markov by the hypothesis at this particular pair of times.
    letI : IsMarkovKernel (K hLast) := hMarkov hLast
    -- Local instance justification (proof-local temporary data): The one-step composition uses the induced s-finite kernel on prefix histories.
    letI : IsSFiniteKernel stepKernel := by
      dsimp [stepKernel]
      infer_instance
    -- Local instance justification (proof-local temporary data): The one-step trajectory rewrites use the s-finiteness of this mapped history row.
    letI :
        IsSFiniteKernel
          ((κhist m).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m)) := by
      simpa [hstepKernel] using
        (inferInstance :
          IsSFiniteKernel
            (stepKernel.map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m)))
    -- Proof comment: the one-step partial trajectory becomes the identity on the stored prefix
    -- paired with the final-step kernel once the successor history is split into `(prefix,last)`.
    rw [ProbabilityTheory.Kernel.partialTraj_succ_self]
    rw [← Kernel.map_comp_right
      (κ := Kernel.id ×ₖ
        ((κhist m).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m)))
      (f := _root_.IicProdIoc (X := fun _ : ℕ ↦ E) m (m + 1))
      (g := historySuccEquiv (E := E) m)
      measurable_IicProdIoc
      (historySuccEquiv (E := E) m).measurable]
    rw [succHistoryEquivLocal_comp_IicProdIoc (E := E) m]
    rw [← Kernel.map_prod_map _ _ measurable_id
      (MeasurableEquiv.symm
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m)).measurable]
    rw [Kernel.map_id]
    rw [hstepKernel]
    rw [← Kernel.map_comp_right _
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m).measurable
      (MeasurableEquiv.symm
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ E) m)).measurable]
    simpa [splitKernel] using Kernel.map_id stepKernel
  have hκhistPrefix :
      ∀ r, r < m →
        κhist r = (finiteDimensionalHistoryKernels K jPrefix hjPrefix) r := by
    intro r hr
    have hrle : r ≤ m := Nat.le_of_lt hr
    -- Proof comment: before the last time, the history families attached to `j` and `jPrefix`
    -- use exactly the same kernels and last-coordinate map.
    simp [κhist, finiteDimensionalHistoryKernels, jPrefix, hr, hrle]
  have hpartialPrefix :
      ∀ r, r ≤ m →
        ProbabilityTheory.Kernel.partialTraj
            (X := fun _ : ℕ ↦ E) (κ := κhist) 0 r =
          ProbabilityTheory.Kernel.partialTraj
            (X := fun _ : ℕ ↦ E)
            (κ := finiteDimensionalHistoryKernels K jPrefix hjPrefix) 0 r := by
    intro r
    induction r with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hr
        have hk : k < m := Nat.lt_of_succ_le hr
        rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ : ℕ ↦ E) (κ := κhist) (Nat.zero_le k)]
        rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ : ℕ ↦ E)
          (κ := finiteDimensionalHistoryKernels K jPrefix hjPrefix) (Nat.zero_le k)]
        rw [ProbabilityTheory.Kernel.partialTraj_succ_self
          (X := fun _ : ℕ ↦ E) (κ := κhist)]
        rw [ProbabilityTheory.Kernel.partialTraj_succ_self
          (X := fun _ : ℕ ↦ E)
          (κ := finiteDimensionalHistoryKernels K jPrefix hjPrefix)]
        rw [hκhistPrefix k hk, ih (Nat.le_of_lt hk)]
  have hsucc :
      finiteDimensional K j hj =
        ProbabilityTheory.Kernel.partialTraj
            (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1) ∘ₖ
          finiteDimensional K jPrefix hjPrefix := by
    -- Proof comment: the successor finite-dimensional kernel factors as the prefix-history law
    -- followed by one additional extension step.
    rw [finiteDimensional, finiteDimensional]
    change
      ProbabilityTheory.Kernel.partialTraj
          (X := fun _ : ℕ ↦ E) (κ := κhist) 0 (m + 1) ∘ₖ
        Kernel.deterministic initialHistory measurable_initialHistory =
      ProbabilityTheory.Kernel.partialTraj
          (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1) ∘ₖ
        (ProbabilityTheory.Kernel.partialTraj
            (X := fun _ : ℕ ↦ E)
            (κ := finiteDimensionalHistoryKernels K jPrefix hjPrefix) 0 m ∘ₖ
          Kernel.deterministic initialHistory measurable_initialHistory)
    rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
      (X := fun _ : ℕ ↦ E) (κ := κhist) (Nat.zero_le m)]
    rw [Kernel.comp_assoc]
    rw [hpartialPrefix m le_rfl]
  -- Local instance justification (proof-local temporary data): The finite prefix law comes from the Markov transitions for this particular chain.
  letI : IsMarkovKernel (finiteDimensional K jPrefix hjPrefix) :=
    finiteDimensional_isMarkov K hMarkov jPrefix hjPrefix
  -- Proof comment: combine the one-step split of the history kernel with the public factorization
  -- of the finite-dimensional law through the final history extension step.
  calc
    (finiteDimensional K j hj x).map (historySuccEquiv (E := E) m) =
        (((ProbabilityTheory.Kernel.partialTraj
            (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1)).map
            (historySuccEquiv (E := E) m)) ∘ₖ
              finiteDimensional K jPrefix hjPrefix) x := by
          rw [hsucc]
          rw [← Kernel.map_apply
            (ProbabilityTheory.Kernel.partialTraj
              (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1) ∘ₖ
                finiteDimensional K jPrefix hjPrefix)
            (historySuccEquiv (E := E) m).measurable x]
          simpa using congrArg
            (fun ξ :
              Kernel E ((Π _ : Finset.Iic m, E) × E) ↦ ξ x)
            (Kernel.map_comp
              (finiteDimensional K jPrefix hjPrefix)
              (ProbabilityTheory.Kernel.partialTraj
                (X := fun _ : ℕ ↦ E) (κ := κhist) m (m + 1))
              (historySuccEquiv (E := E) m))
    _ = (splitKernel ∘ₖ finiteDimensional K jPrefix hjPrefix) x := by
          rw [hsplitKernel]
    _ = (finiteDimensional K jPrefix hjPrefix x) ⊗ₘ stepKernel := by
          simpa only [splitKernel, Kernel.comp_apply] using
            (Measure.compProd_eq_comp_prod
              (μ := finiteDimensional K jPrefix hjPrefix x)
              (κ := stepKernel)).symm

/-- Deleting the terminal coordinate of an ordered chain recovers the
prefix finite-dimensional law. -/
theorem finiteDimensional_map_prefix
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {m : ℕ}
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (j : Π _ : Finset.Iic (m + 1), I) (hj : StrictMono j) (x : E) :
    let jPrefix : Π _ : Finset.Iic m, I := fun i ↦
      j ⟨i.1, Finset.mem_Iic.2
        (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩
    let hjPrefix : StrictMono jPrefix := fun i k hik ↦ hj (by simpa using hik)
    (finiteDimensional K j hj x).map
        (fun z : Π _ : Finset.Iic (m + 1), E ↦
          Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ E) (Nat.le_succ m) z) =
      (finiteDimensional K jPrefix hjPrefix x :
        Measure (Π _ : Finset.Iic m, E)) := by
  let jPrefix : Π _ : Finset.Iic m, I := fun i ↦
    j ⟨i.1, Finset.mem_Iic.2
      (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩
  let hjPrefix : StrictMono jPrefix := fun i k hik ↦ hj (by simpa using hik)
  let prefixProjection : ((Π _ : Finset.Iic m, E) × E) → Π _ : Finset.Iic m, E := Prod.fst
  let lastPrefix : (Π _ : Finset.Iic m, E) → E := fun z ↦ z ⟨m, Finset.mem_Iic.2 le_rfl⟩
  let hLastIdx :
      (⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ : Finset.Iic (m + 1)) <
        ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := lastIic_lt_succLast m
  let hLast :
      j ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ <
        j ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := hj hLastIdx
  let hlastPrefixMeasurable : Measurable lastPrefix := by
    fun_prop
  -- Local instance justification (proof-local temporary data): The first marginal identity needs the last transition of this chain to be Markov.
  letI : IsMarkovKernel (K hLast) := hMarkov hLast
  -- Local instance justification (proof-local temporary data): The finite prefix kernel is Markov by the given pointwise transition hypothesis.
  letI :
      IsMarkovKernel (finiteDimensional K jPrefix hjPrefix) :=
    finiteDimensional_isMarkov K hMarkov jPrefix hjPrefix
  have hcomp :
      prefixProjection ∘ historySuccEquiv (E := E) m =
        (fun z : Π _ : Finset.Iic (m + 1), E ↦
          Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ E) (Nat.le_succ m) z) := by
    -- Proof comment: the first coordinate of the split history is exactly the prefix tuple.
    funext z
    simp [prefixProjection, historySuccEquiv_apply]
  -- Proof comment: rewrite the prefix marginal through the split equivalence and then take the
  -- first marginal of the composition-product measure.
  calc
    (finiteDimensional K j hj x).map
        (fun z : Π _ : Finset.Iic (m + 1), E ↦
          Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ E) (Nat.le_succ m) z) =
        (((finiteDimensional K j hj x).map
            (historySuccEquiv (E := E) m)).map prefixProjection) := by
          symm
          rw [Measure.map_map measurable_fst (historySuccEquiv (E := E) m).measurable]
          exact congrArg (fun f ↦ Measure.map f ((finiteDimensional K j hj) x))
            hcomp
    _ =
        (((finiteDimensional K jPrefix hjPrefix x) ⊗ₘ
            Kernel.comap (K hLast) lastPrefix hlastPrefixMeasurable).map
              prefixProjection) := by
          rw [finiteDimensional_map_historySuccEquiv
            (E := E) (K := K) (hMarkov := hMarkov) (j := j) (hj := hj) (x := x)]
    _ =
        ((((finiteDimensional K jPrefix hjPrefix x) ⊗ₘ
            Kernel.comap (K hLast) lastPrefix hlastPrefixMeasurable).fst)) := by
          rw [Measure.fst]
    _ = finiteDimensional K jPrefix hjPrefix x := by
          rw [Measure.fst_compProd]

/-- `deleteOneIicEmbedding k` is the canonical ordered embedding
omitting the positive coordinate `k.succ`. -/
private noncomputable def deleteOneIicEmbedding (n : ℕ) (k : Fin (n + 1)) :
    Finset.Iic n ↪o Finset.Iic (n + 1) :=
  (((Finset.iicOrderIsoFin n).toOrderEmbedding.trans
      (Fin.succAboveOrderEmb k.succ)).trans
    (Finset.iicOrderIsoFin (n + 1)).symm.toOrderEmbedding)

/-- `deleteOneIicEmbedding` is exactly the transported
`Fin.succAbove` map. -/
private theorem deleteOneIicEmbedding_apply
    (n : ℕ) (k : Fin (n + 1)) (i : Finset.Iic n) :
    deleteOneIicEmbedding n k i =
      (Finset.iicOrderIsoFin (n + 1)).symm (k.succ.succAbove ((Finset.iicOrderIsoFin n) i)) := by
  rfl

/-- Deleting a positive coordinate still fixes the bottom index. -/
private theorem deleteOneIicEmbedding_zero
    (n : ℕ) (k : Fin (n + 1)) :
    deleteOneIicEmbedding n k ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ =
      ⟨0, Finset.mem_Iic.2 (Nat.zero_le (n + 1))⟩ := by
  -- Proof comment: after transporting to `Fin`, the deleted coordinate is positive, so
  -- `succAbove` sends `0` to `0`.
  rw [deleteOneIicEmbedding_apply]
  change (Finset.iicOrderIsoFin (n + 1)).symm (k.succ.succAbove 0) =
    ⟨0, Finset.mem_Iic.2 (Nat.zero_le (n + 1))⟩
  rw [Fin.succ_succAbove_zero]
  rfl

/-- Deleting the last coordinate is exactly the existing prefix
inclusion. -/
private theorem deleteOneIicEmbedding_last_eq_prefix
    (n : ℕ) :
    ∀ i : Finset.Iic n,
      deleteOneIicEmbedding n (Fin.last n) i =
        ⟨i.1, Finset.mem_Iic.2
          (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩ := by
  intro i
  -- Proof comment: deleting the final coordinate is just `Fin.castSucc` transported through the
  -- `Finset.Iic`/`Fin` order isomorphisms.
  cases i with
  | mk val hval =>
      simp [deleteOneIicEmbedding, Finset.iicOrderIsoFin,
        Fin.succAbove_last]

/-- Deleting an interior coordinate preserves the terminal index. -/
private theorem deleteOneIicEmbedding_preserves_last
    {m : ℕ} (k : Fin (m + 1)) :
    deleteOneIicEmbedding (m + 1) k.castSucc ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ =
      ⟨m + 2, Finset.mem_Iic.2 le_rfl⟩ := by
  -- Proof comment: after transporting to `Fin`, the deleted coordinate is
  -- `k.castSucc.succ`, which is not the terminal index, so `succAbove` fixes `Fin.last`.
  change (Finset.iicOrderIsoFin (m + 2)).symm (k.castSucc.succ.succAbove (Fin.last (m + 1))) =
      (Finset.iicOrderIsoFin (m + 2)).symm (Fin.last (m + 2))
  exact congrArg ((Finset.iicOrderIsoFin (m + 2)).symm)
    (Fin.succAbove_ne_last_last (a := k.castSucc.succ)
      (by
        simpa using
          (Fin.succ_ne_last_iff k.castSucc).2 (Fin.castSucc_ne_last k)))

/-- On prefix coordinates, deleting `k.castSucc` from the longer chain
agrees with deleting `k` from the shorter chain and then casting that result into the longer
target. -/
private theorem deleteOneIicEmbedding_castSucc_prefix
    {m : ℕ} (k : Fin (m + 1)) (i : Finset.Iic m) :
    deleteOneIicEmbedding (m + 1) k.castSucc
      ⟨i.1, Finset.mem_Iic.2
        (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩ =
      ⟨(deleteOneIicEmbedding m k i).1, Finset.mem_Iic.2
        (Nat.le_trans
          (Finset.mem_Iic.mp (deleteOneIicEmbedding m k i).2)
          (Nat.le_succ (m + 1)))⟩ := by
  -- Proof comment: after transporting both delete-one maps to `Fin`, the prefix coordinate
  -- identity is exactly `Fin.castSucc_succAbove_castSucc`.
  change
    (Finset.iicOrderIsoFin (m + 2)).symm
      ((k.castSucc.succ).succAbove (((Finset.iicOrderIsoFin m) i).castSucc)) =
      (Finset.iicOrderIsoFin (m + 2)).symm ((k.succ.succAbove ((Finset.iicOrderIsoFin m) i)).castSucc)
  congr 1
  rw [Fin.succ_castSucc]
  exact Fin.castSucc_succAbove_castSucc (i := k.succ) (j := (Finset.iicOrderIsoFin m) i)

/-- After deleting an interior coordinate, splitting the shortened
history is the same as first splitting the long history and then deleting the corresponding
prefix coordinate. -/
private theorem deleteOneIicEmbedding_split_castSucc
    {m : ℕ} (k : Fin (m + 1)) :
    (fun z : Π _ : Finset.Iic (m + 2), E ↦
      historySuccEquiv (E := E) m
        (fun i : Finset.Iic (m + 1) ↦ z (deleteOneIicEmbedding (m + 1) k.castSucc i))) =
      (fun z : Π _ : Finset.Iic (m + 2), E ↦
        Prod.map
          (fun y : Π _ : Finset.Iic (m + 1), E ↦
            fun i : Finset.Iic m ↦ y (deleteOneIicEmbedding m k i))
          _root_.id
          (historySuccEquiv (E := E) (m + 1) z)) := by
  -- Proof comment: compare both split histories componentwise; on prefix coordinates the two
  -- delete-one maps differ only by `Fin.castSucc_succAbove_castSucc`, and the terminal
  -- coordinate is preserved by the previous lemma.
  funext z
  apply Prod.ext
  · ext i
    -- Proof comment: the prefix component is exactly the dedicated cast-stable delete-one
    -- transport from the previous helper.
    rw [historySuccEquiv_apply, historySuccEquiv_apply]
    change
      z (deleteOneIicEmbedding (m + 1) k.castSucc
        ⟨i.1, Finset.mem_Iic.2
          (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩) =
        z ⟨(deleteOneIicEmbedding m k i).1, Finset.mem_Iic.2
          (Nat.le_trans
            (Finset.mem_Iic.mp (deleteOneIicEmbedding m k i).2)
            (Nat.le_succ (m + 1)))⟩
    rw [deleteOneIicEmbedding_castSucc_prefix (k := k) (i := i)]
  · -- Proof comment: interior deletion leaves the terminal coordinate untouched.
    rw [historySuccEquiv_apply, historySuccEquiv_apply]
    change z (deleteOneIicEmbedding (m + 1) k.castSucc ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩) =
        z ⟨m + 2, Finset.mem_Iic.2 le_rfl⟩
    rw [deleteOneIicEmbedding_preserves_last (k := k)]

/-- If the deleted prefix coordinate is not the last prefix index, then
the last prefix coordinate is preserved by `deleteOneIicEmbedding`. -/
private theorem deleteOneIicEmbedding_preserves_prefix_last_of_ne_last
    {m : ℕ} (k : Fin (m + 1)) (hk : k ≠ Fin.last m) :
    deleteOneIicEmbedding m k ⟨m, Finset.mem_Iic.2 le_rfl⟩ =
      ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ := by
  -- Proof comment: when the deleted prefix coordinate is not the terminal one, the transported
  -- `Fin.succAbove` leaves `Fin.last` unchanged.
  change (Finset.iicOrderIsoFin (m + 1)).symm (k.succ.succAbove (Fin.last m)) =
      (Finset.iicOrderIsoFin (m + 1)).symm (Fin.last (m + 1))
  exact congrArg ((Finset.iicOrderIsoFin (m + 1)).symm)
    (Fin.succAbove_ne_last_last (a := k.succ) ((Fin.succ_ne_last_iff k).2 hk))

/-- The delete-one projection on a split prefix history is measurable. -/
private theorem measurable_deleteOneIicSplitProjection
    {m : ℕ} (k : Fin (m + 1)) :
    Measurable
      (fun y : Π _ : Finset.Iic (m + 1), E ↦
        fun i : Finset.Iic m ↦ y (deleteOneIicEmbedding m k i)) := by
  -- Proof comment: every coordinate of the shortened prefix history is still just evaluation at a
  -- fixed coordinate of the original prefix history.
  refine Measurable.of_eval ?_
  intro i
  exact measurable_pi_apply (deleteOneIicEmbedding m k i)

/-- After deleting one interior coordinate, pushing the shortened
history law through the split-history equivalence is the same as splitting first and then deleting
the corresponding prefix coordinate. -/
private theorem measure_map_deleteOneIicEmbedding_split_castSucc
    {m : ℕ} (μ : Measure (Π _ : Finset.Iic (m + 2), E)) (k : Fin (m + 1)) :
    (μ.map
        (fun z : Π _ : Finset.Iic (m + 2), E ↦
          fun i : Finset.Iic (m + 1) ↦ z (deleteOneIicEmbedding (m + 1) k.castSucc i))).map
        (historySuccEquiv (E := E) m) =
      μ.map
        (Prod.map
          (fun y : Π _ : Finset.Iic (m + 1), E ↦
            fun i : Finset.Iic m ↦ y (deleteOneIicEmbedding m k i))
          _root_.id ∘ historySuccEquiv (E := E) (m + 1)) := by
  -- Proof comment: compose the two left-hand maps, then rewrite the composite by the previously
  -- established split/delete identity.
  rw [Measure.map_map
    (historySuccEquiv (E := E) m).measurable
    (by
      refine Measurable.of_eval ?_
      intro i
      exact measurable_pi_apply (deleteOneIicEmbedding (m + 1) k.castSucc i))]
  congr 1
  funext z
  simpa [Function.comp] using congrFun (deleteOneIicEmbedding_split_castSucc (E := E) k) z

/-- Pointwise equal ordered chains yield the same finite-dimensional
kernel. -/
theorem finiteDimensional_apply_congr
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    {j j' : Π _ : Finset.Iic n, I} (hj : StrictMono j) (hj' : StrictMono j')
    (hjj' : j = j') (x : E) :
    finiteDimensional K j hj x =
      finiteDimensional K j' hj' x := by
  -- Proof comment: once the chain functions agree, proof irrelevance identifies the two
  -- strict-monotonicity witnesses, so the kernels are definitionally the same.
  subst hjj'
  have hstrict : hj = hj' := Subsingleton.elim _ _
  subst hstrict
  rfl

/-- The canonical delete-one map at the last coordinate is the already
proved prefix marginal theorem. -/
private theorem finiteDimensional_map_deleteOneLast
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (j : Π _ : Finset.Iic (n + 1), I) (hj : StrictMono j) (x : E) :
    (finiteDimensional K j hj x).map
        (fun z : Π _ : Finset.Iic (n + 1), E ↦
          fun i : Finset.Iic n ↦ z (deleteOneIicEmbedding n (Fin.last n) i)) =
      finiteDimensional K
        (fun i ↦ j (deleteOneIicEmbedding n (Fin.last n) i))
        (hj.comp (deleteOneIicEmbedding n (Fin.last n)).strictMono) x := by
  -- Proof comment: deleting the final coordinate is exactly the canonical prefix restriction, so
  -- the result is the previously proved prefix marginal theorem.
  have hProjection :
      (fun (z : Π _ : Finset.Iic (n + 1), E) (i : Finset.Iic n) ↦
        z (deleteOneIicEmbedding n (Fin.last n) i)) =
      (fun z ↦ Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ E) (Nat.le_succ n) z) := by
    funext z i
    rw [deleteOneIicEmbedding_last_eq_prefix, frestrictLe₂_apply]
  rw [hProjection]
  simpa only [deleteOneIicEmbedding_last_eq_prefix] using
    finiteDimensional_map_prefix (E := E) K hMarkov j hj x

/-- If a tail kernel only depends on a measurable base map `f`, then
mapping the corresponding comp-product along `Prod.map f _root_.id` recovers the comp-product over the
pushed-forward base law. -/
private theorem compProd_map_base_eq_compProd
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ]
    (f : A → B) (hf : Measurable f)
    (κ : Kernel B C) [IsSFiniteKernel κ] :
    ((μ ⊗ₘ Kernel.comap κ f hf).map (Prod.map f _root_.id)) =
      μ.map f ⊗ₘ κ := by
  -- Proof comment: first rewrite the comp-product as a kernel composition, then push the base
  -- map through the product kernel and reassemble the pushed-forward comp-product.
  calc
    ((μ ⊗ₘ Kernel.comap κ f hf).map (Prod.map f _root_.id)) =
        (Kernel.deterministic (Prod.map f _root_.id) (by fun_prop)) ∘ₘ
          (μ ⊗ₘ Kernel.comap κ f hf) := by
            rw [Measure.deterministic_comp_eq_map]
    _ = ((Kernel.deterministic (Prod.map f _root_.id) (by fun_prop)) ∘ₖ
          (Kernel.id ×ₖ Kernel.comap κ f hf)) ∘ₘ μ := by
            rw [Measure.compProd_eq_comp_prod, Measure.comp_assoc]
    _ = (((Kernel.id ×ₖ Kernel.comap κ f hf).map (Prod.map f _root_.id)) ∘ₘ μ) := by
            rw [Kernel.deterministic_comp_eq_map]
    _ = (((Kernel.id.map f) ×ₖ Kernel.comap κ f hf) ∘ₘ μ) := by
            rw [Kernel.map_prod_eq (κ := Kernel.id) (η := Kernel.comap κ f hf) hf]
    _ = (((Kernel.id.comap f hf) ×ₖ Kernel.comap κ f hf) ∘ₘ μ) := by
            rw [Kernel.id_map hf, Kernel.id_comap hf]
    _ = (((Kernel.id ×ₖ κ).comap f hf) ∘ₘ μ) := by
            rw [Kernel.comap_prod]
    _ = (((Kernel.id ×ₖ κ) ∘ₖ Kernel.deterministic f hf) ∘ₘ μ) := by
            rw [Kernel.comp_deterministic_eq_comap]
    _ = ((Kernel.id ×ₖ κ) ∘ₘ ((Kernel.deterministic f hf) ∘ₘ μ)) := by
            rw [← Measure.comp_assoc]
    _ = ((Kernel.id ×ₖ κ) ∘ₘ μ.map f) := by
            rw [Measure.deterministic_comp_eq_map]
    _ = μ.map f ⊗ₘ κ := by
            rw [Measure.compProd_eq_comp_prod]

/-- After splitting a two-step chain `(a,b,c)`, forgetting the middle
state turns the iterated comp-product into the comp-product with the composed kernel. -/
private theorem compProd_map_forgetMiddle_eq_compProd_comp
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ]
    (κ₁ : Kernel A B) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel B C) [IsSFiniteKernel κ₂] :
    (((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft A κ₂).map
        (fun p : (A × B) × C ↦ (p.1.1, p.2))) =
      μ ⊗ₘ (κ₂ ∘ₖ κ₁) := by
  -- Proof comment: reassociate the triple law to `A × (B × C)`, project away the middle state
  -- on the second factor, and identify the resulting kernel with `κ₂ ∘ₖ κ₁`.
  have hforget :
      (fun p : (A × B) × C ↦ (p.1.1, p.2)) =
        Prod.map _root_.id Prod.snd ∘ MeasurableEquiv.prodAssoc := by
    funext p
    rfl
  calc
    (((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft A κ₂).map
        (fun p : (A × B) × C ↦ (p.1.1, p.2))) =
        ((((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft A κ₂).map
            MeasurableEquiv.prodAssoc).map (Prod.map _root_.id Prod.snd)) := by
              rw [Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
              exact congrArg
                (fun g ↦ Measure.map g (((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft A κ₂))) hforget.symm
    _ = ((μ ⊗ₘ (κ₁ ⊗ₖ Kernel.prodMkLeft A κ₂)).map (Prod.map _root_.id Prod.snd)) := by
          rw [Measure.compProd_assoc']
    _ = μ ⊗ₘ Kernel.snd (κ₁ ⊗ₖ Kernel.prodMkLeft A κ₂) := by
          rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (by fun_prop)]
          rw [← Kernel.map_prod_map
            (κ := Kernel.id) (η := κ₁ ⊗ₖ Kernel.prodMkLeft A κ₂) measurable_id measurable_snd]
          rw [Kernel.map_id, Kernel.snd_eq, ← Measure.compProd_eq_comp_prod]
    _ = μ ⊗ₘ (κ₂ ∘ₖ κ₁) := by
          rw [Kernel.comp_eq_snd_compProd]

/-- A positive missing coordinate in a `Fin (n + 2)` subchain yields a
factorization through one `succAbove`. -/
private theorem factorSubchainThroughDeleteOneFin
    {m n : ℕ} (hmn : m ≤ n)
    (e : Fin (m + 1) ↪o Fin (n + 2)) (hzero : e 0 = 0) :
    ∃ k : Fin (n + 1), ∃ e' : Fin (m + 1) ↪o Fin (n + 1),
      ∀ i, k.succ.succAbove (e' i) = e i := by
  classical
  have hlt : m + 1 < n + 2 := by omega
  have hnotSurj : ¬ Function.Surjective e := by
    intro hsurj
    exact (not_le_of_gt hlt) (Fin.le_of_surjective e hsurj)
  rw [Function.Surjective] at hnotSurj
  push Not at hnotSurj
  rcases hnotSurj with ⟨p, hp⟩
  have hp0 : p ≠ 0 := by
    intro hp0'
    apply hp 0
    simpa [hp0'] using hzero
  let k : Fin (n + 1) := p.pred hp0
  have hk : k.succ = p := Fin.succ_pred p hp0
  let e' : Fin (m + 1) ↪o Fin (n + 1) :=
    { toFun := fun i => Fin.predAbove k (e i)
      inj' := by
        intro i j hij
        have hi' : e i ≠ k.succ := by
          intro hi
          exact hp i (by simpa [hk] using hi)
        have hj' : e j ≠ k.succ := by
          intro hj
          exact hp j (by simpa [hk] using hj)
        apply e.injective
        calc
          e i = k.succ.succAbove (Fin.predAbove k (e i)) := by
            symm
            exact Fin.succ_succAbove_predAbove (p := k) (i := e i) hi'
          _ = k.succ.succAbove (Fin.predAbove k (e j)) := by
            simpa using congrArg (k.succ.succAbove) hij
          _ = e j := Fin.succ_succAbove_predAbove (p := k) (i := e j) hj'
      map_rel_iff' := by
        intro i j
        constructor
        · intro hij
          have hi' : e i ≠ k.succ := by
            intro hi
            exact hp i (by simpa [hk] using hi)
          have hj' : e j ≠ k.succ := by
            intro hj
            exact hp j (by simpa [hk] using hj)
          have hmap :
              k.succ.succAbove (Fin.predAbove k (e i)) ≤
                k.succ.succAbove (Fin.predAbove k (e j)) := by
            exact (Fin.succAboveOrderEmb k.succ).monotone hij
          have h' : e i ≤ e j := by
            simpa [Fin.succ_succAbove_predAbove (p := k) (i := e i) hi',
              Fin.succ_succAbove_predAbove (p := k) (i := e j) hj'] using hmap
          exact e.map_rel_iff.mp h'
        · intro hij
          exact (Fin.predAbove_right_monotone k) (e.map_rel_iff.mpr hij) }
  refine ⟨k, e', ?_⟩
  intro i
  exact Fin.succ_succAbove_predAbove (p := k) (i := e i) (by
    intro hi
    exact hp i (by simpa [hk] using hi))

/-- Every bottom-preserving subchain of `Finset.Iic (n + 1)` factors
through one canonical delete-one embedding. -/
private theorem factorSubchainThroughDeleteOne
    {m n : ℕ} (hmn : m ≤ n)
    (e : Finset.Iic m ↪o Finset.Iic (n + 1))
    (hzero :
      e ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ =
        ⟨0, Finset.mem_Iic.2 (Nat.zero_le (n + 1))⟩) :
    ∃ k : Fin (n + 1), ∃ e' : Finset.Iic m ↪o Finset.Iic n,
      (∀ i, deleteOneIicEmbedding n k (e' i) = e i) ∧
      e' ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ =
        ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ := by
  let eFin : Fin (m + 1) ↪o Fin (n + 2) :=
    ((Finset.iicOrderIsoFin m).symm.toOrderEmbedding.trans e).trans
      (Finset.iicOrderIsoFin (n + 1)).toOrderEmbedding
  have hzeroFin : eFin 0 = 0 := by
    -- Proof comment: transporting the bottom-preserving hypothesis through the two order
    -- isomorphisms turns it into the `Fin`-level zero-coordinate condition.
    simpa [eFin, Finset.iicOrderIsoFin] using
      congrArg ((Finset.iicOrderIsoFin (n + 1))) hzero
  rcases factorSubchainThroughDeleteOneFin hmn eFin hzeroFin with ⟨k, eFin', hfactor⟩
  let e' : Finset.Iic m ↪o Finset.Iic n :=
    ((Finset.iicOrderIsoFin m).toOrderEmbedding.trans eFin').trans
      (Finset.iicOrderIsoFin n).symm.toOrderEmbedding
  have hdelete : ∀ i, deleteOneIicEmbedding n k (e' i) = e i := by
    intro i
    -- Proof comment: after transporting the shortened chain back to `Finset.Iic`, the desired
    -- factorization is exactly the `Fin`-level `succAbove` identity proved above.
    calc
      deleteOneIicEmbedding n k (e' i) =
          (Finset.iicOrderIsoFin (n + 1)).symm (k.succ.succAbove (eFin' ((Finset.iicOrderIsoFin m) i))) := by
            rw [deleteOneIicEmbedding_apply]
            change (Finset.iicOrderIsoFin (n + 1)).symm
                (k.succ.succAbove
                  ((Finset.iicOrderIsoFin n) ((Finset.iicOrderIsoFin n).symm (eFin' ((Finset.iicOrderIsoFin m) i))))) =
              (Finset.iicOrderIsoFin (n + 1)).symm (k.succ.succAbove (eFin' ((Finset.iicOrderIsoFin m) i)))
            rw [(Finset.iicOrderIsoFin n).apply_symm_apply]
      _ = (Finset.iicOrderIsoFin (n + 1)).symm (eFin ((Finset.iicOrderIsoFin m) i)) := by
            exact congrArg ((Finset.iicOrderIsoFin (n + 1)).symm) (hfactor ((Finset.iicOrderIsoFin m) i))
      _ = e i := by
            rw [show (Finset.iicOrderIsoFin (n + 1)).symm (eFin ((Finset.iicOrderIsoFin m) i)) =
                (Finset.iicOrderIsoFin (n + 1)).symm
                  ((Finset.iicOrderIsoFin (n + 1)) (e ((Finset.iicOrderIsoFin m).symm ((Finset.iicOrderIsoFin m) i)))) by
                  rfl]
            rw [(Finset.iicOrderIsoFin (n + 1)).symm_apply_apply, (Finset.iicOrderIsoFin m).symm_apply_apply]
  refine ⟨k, e', hdelete, ?_⟩
  apply (deleteOneIicEmbedding n k).injective
  -- Proof comment: both images of the bottom index agree with the preserved bottom point in the
  -- larger chain, so injectivity of `deleteOneIicEmbedding` recovers the shortened bottom point.
  calc
    deleteOneIicEmbedding n k (e' ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩) =
        e ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ := hdelete _
    _ = ⟨0, Finset.mem_Iic.2 (Nat.zero_le (n + 1))⟩ := hzero
    _ = deleteOneIicEmbedding n k ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ := by
      symm
      exact deleteOneIicEmbedding_zero n k

/-- An order embedding of a finite initial segment into itself is the
identity. -/
private theorem orderEmbedding_iic_eq_id {n : ℕ} (e : Finset.Iic n ↪o Finset.Iic n) :
    (e : Finset.Iic n → Finset.Iic n) = _root_.id := by
  funext i
  -- Proof comment: strict monotonicity on the finite chain forces both `e i ≤ i` and `i ≤ e i`,
  -- hence every coordinate is fixed.
  exact le_antisymm (StrictMono.apply_le e.strictMono) (StrictMono.le_apply e.strictMono)

/-- After splitting a history of length `n + 2`, deleting the
penultimate coordinate is the same as splitting the prefix once more and forgetting the middle
state. -/
private theorem deleteLastAfterSuccHistory_eq_forgetMiddle
    {n : ℕ} :
    let deletePrefix :
        (Π _ : Finset.Iic (n + 1), E) → Π _ : Finset.Iic n, E :=
      fun y i ↦ y (deleteOneIicEmbedding n (Fin.last n) i)
    Prod.map deletePrefix _root_.id ∘ historySuccEquiv (E := E) (n + 1) =
      (fun p : ((Π _ : Finset.Iic n, E) × E) × E ↦ (p.1.1, p.2)) ∘
        Prod.map (historySuccEquiv (E := E) n) _root_.id ∘
          historySuccEquiv (E := E) (n + 1) := by
  let deletePrefix :
      (Π _ : Finset.Iic (n + 1), E) → Π _ : Finset.Iic n, E :=
    fun y i ↦ y (deleteOneIicEmbedding n (Fin.last n) i)
  -- Proof comment: compare the two descriptions after evaluating the stored prefix and final
  -- coordinates componentwise.
  funext z
  apply Prod.ext
  · ext i
    simp [deletePrefix, historySuccEquiv_apply, deleteOneIicEmbedding_last_eq_prefix]
  · simp [historySuccEquiv_apply]

/-- Deleting a nonterminal positive coordinate and then taking the split
prefix chain agrees with first taking the original split prefix chain and then deleting that
prefix coordinate. -/
private theorem deleteOneInteriorPrefixChain_eq
    {n : ℕ} (j : Π _ : Finset.Iic (n + 2), I) (k : Fin (n + 1)) :
    (fun i : Finset.Iic n ↦
      j (deleteOneIicEmbedding (n + 1) k.castSucc
        ⟨i.1, Finset.mem_Iic.2
          (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩)) =
      (fun i : Finset.Iic n ↦
        j ⟨(deleteOneIicEmbedding n k i).1, Finset.mem_Iic.2
          (Nat.le_trans
            (Finset.mem_Iic.mp (deleteOneIicEmbedding n k i).2)
            (Nat.le_succ (n + 1)))⟩) := by
  -- Proof comment: this is exactly the cast-stable delete-one identity from the prefix-transport
  -- helper, repackaged as equality of chain functions.
  funext i
  exact congrArg j (deleteOneIicEmbedding_castSucc_prefix (k := k) (i := i))

/-- The last-step kernel in the interior delete-one split law is the
direct tail kernel from the original chain. -/
private theorem deleteOneInteriorTailKernel_eq
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic (n + 2), I) (hj : StrictMono j)
    (k : Fin (n + 1)) (hk : k ≠ Fin.last n) :
    let jDelete : Π _ : Finset.Iic (n + 1), I := fun i ↦
      j (deleteOneIicEmbedding (n + 1) k.castSucc i)
    let hDelete :
        jDelete ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ <
          jDelete ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ :=
      hj.comp (deleteOneIicEmbedding (n + 1) k.castSucc).strictMono (lastIic_lt_succLast n)
    let hLast :
        j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ <
          j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ :=
      hj (show
        (⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ : Finset.Iic (n + 2)) <
          ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ by
            simpa using Nat.lt_succ_self (n + 1))
    Kernel.comap
        (K hDelete)
        (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_historyLast (E := E) (n := n)) =
      Kernel.comap
        (K hLast)
        (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_historyLast (E := E) (n := n)) := by
  intro jDelete hDelete hLast
  -- Proof comment: the deleted chain keeps the last prefix state and the terminal state, so the
  -- final-step inequality for `jDelete` is exactly the original direct tail inequality.
  have hDeleteLeft :
      jDelete ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ =
        j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ := by
    dsimp [jDelete]
    rw [deleteOneIicEmbedding_castSucc_prefix
      (k := k) (i := ⟨n, Finset.mem_Iic.2 le_rfl⟩)]
    rw [deleteOneIicEmbedding_preserves_prefix_last_of_ne_last (k := k) hk]
  have hDeleteRight :
      jDelete ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ =
        j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ := by
    dsimp [jDelete]
    rw [deleteOneIicEmbedding_preserves_last (k := k)]
  have hDelete' :
      j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ <
        j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ := by
    rw [← hDeleteLeft, ← hDeleteRight]
    exact hDelete
  have hStep : hDelete' = hLast := by
    apply Subsingleton.elim
  ext y s hs
  have hTerm :
      (K hDelete') (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s =
        (K hLast) (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s := by
    simpa using congrArg
      (fun hlt ↦ K hlt (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s) hStep
  simp only [Kernel.comap_apply']
  convert hTerm using 1
  simp [hDeleteLeft, hDeleteRight]

/-- Deleting the penultimate time reduces the last two transition
steps to their Chapman--Kolmogorov composite. -/
private theorem finiteDimensional_map_deletePenultimate
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K)
    (x : E) {n : ℕ}
    (j : Π _ : Finset.Iic (n + 2), I) (hj : StrictMono j) :
    (finiteDimensional K j hj x).map
        (fun z : Π _ : Finset.Iic (n + 2), E ↦
          fun i : Finset.Iic (n + 1) ↦
            z (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc i)) =
      finiteDimensional K
        (fun i ↦ j (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc i))
        (hj.comp (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc).strictMono) x := by
  let deleteProjection :
      (Π _ : Finset.Iic (n + 2), E) → Π _ : Finset.Iic (n + 1), E :=
    fun z i ↦ z (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc i)
  let deletePrefix :
      (Π _ : Finset.Iic (n + 1), E) → Π _ : Finset.Iic n, E :=
    fun y i ↦ y (deleteOneIicEmbedding n (Fin.last n) i)
  let eLong := historySuccEquiv (E := E) (n + 1)
  let eShort := historySuccEquiv (E := E) n
  let splitLong : (Π _ : Finset.Iic (n + 2), E) → (Π _ : Finset.Iic (n + 1), E) × E :=
    eLong
  let splitShort : (Π _ : Finset.Iic (n + 1), E) → (Π _ : Finset.Iic n, E) × E :=
    eShort
  let forgetMiddle : ((Π _ : Finset.Iic n, E) × E) × E → (Π _ : Finset.Iic n, E) × E :=
    fun p ↦ (p.1.1, p.2)
  let jPrefixLong : Π _ : Finset.Iic (n + 1), I := fun i ↦
    j ⟨i.1, Finset.mem_Iic.2
      (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ (n + 1)))⟩
  let hjPrefixLong : StrictMono jPrefixLong := fun i i' hii' ↦ hj (by simpa using hii')
  let jPrefixShort : Π _ : Finset.Iic n, I := fun i ↦
    jPrefixLong ⟨i.1, Finset.mem_Iic.2
      (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩
  let hjPrefixShort : StrictMono jPrefixShort :=
    fun i i' hii' ↦ hjPrefixLong (by simpa using hii')
  let jDelete : Π _ : Finset.Iic (n + 1), I := fun i ↦
    j (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc i)
  let hjDelete : StrictMono jDelete :=
    hj.comp (deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc).strictMono
  let lastPrefixShort : (Π _ : Finset.Iic n, E) → E := fun z ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let hStep1 :
      j ⟨n, Finset.mem_Iic.2 (by omega)⟩ <
        j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ :=
    hj (show
      (⟨n, Finset.mem_Iic.2 (by omega)⟩ : Finset.Iic (n + 2)) <
        ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ by
          simpa using Nat.lt_succ_self n)
  let hStep2 :
      j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ <
        j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ :=
    hj (show
      (⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ : Finset.Iic (n + 2)) <
        ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ by
          simpa using Nat.lt_succ_self (n + 1))
  let hDirect :
      j ⟨n, Finset.mem_Iic.2 (by omega)⟩ <
        j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ := hStep1.trans hStep2
  let κ1 : Kernel (Π _ : Finset.Iic n, E) E :=
    Kernel.comap (K hStep1) lastPrefixShort (measurable_historyLast (E := E) (n := n))
  let κDirect : Kernel (Π _ : Finset.Iic n, E) E :=
    Kernel.comap (K hDirect) lastPrefixShort (measurable_historyLast (E := E) (n := n))
  let tailLong : Kernel (Π _ : Finset.Iic (n + 1), E) E :=
    Kernel.comap
      (K hStep2)
      (fun z : Π _ : Finset.Iic (n + 1), E ↦ z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_historyLast (E := E) (n := n + 1))
  let tailSplit : Kernel ((Π _ : Finset.Iic n, E) × E) E :=
    Kernel.prodMkLeft (Π _ : Finset.Iic n, E) (K hStep2)
  -- Local instance justification (proof-local temporary data): The first of the final two transitions is Markov by the hypothesis at this pair of times.
  letI : IsMarkovKernel (K hStep1) := hMarkov hStep1
  -- Local instance justification (proof-local temporary data): The second of the final two transitions is Markov by the hypothesis at this pair of times.
  letI : IsMarkovKernel (K hStep2) := hMarkov hStep2
  -- Local instance justification (proof-local temporary data): The prefix through the penultimate time has Markov transitions from the given family.
  letI :
      IsMarkovKernel (finiteDimensional K jPrefixLong hjPrefixLong) :=
    finiteDimensional_isMarkov K hMarkov jPrefixLong hjPrefixLong
  -- Local instance justification (proof-local temporary data): The prefix before the final two transitions has Markov transitions from the given family.
  letI :
      IsMarkovKernel (finiteDimensional K jPrefixShort hjPrefixShort) :=
    finiteDimensional_isMarkov K hMarkov jPrefixShort hjPrefixShort
  -- Local instance justification (proof-local temporary data): Integrating out the middle state uses s-finiteness of the first history transition.
  letI : IsSFiniteKernel κ1 := by
    dsimp [κ1]
    infer_instance
  -- Local instance justification (proof-local temporary data): Integrating out the middle state uses s-finiteness of the lifted second transition.
  letI : IsSFiniteKernel tailSplit := by
    dsimp [tailSplit]
    infer_instance
  have hforgetFn :
      Prod.map deletePrefix _root_.id ∘ splitLong =
        forgetMiddle ∘ Prod.map splitShort _root_.id ∘ splitLong := by
    -- Proof comment: deleting the penultimate coordinate after the first split is exactly the
    -- same as splitting once more and then forgetting the middle state.
    simpa [deletePrefix, splitLong, splitShort, forgetMiddle] using
      (deleteLastAfterSuccHistory_eq_forgetMiddle (E := E) (n := n))
  have htailLong :
      tailLong = Kernel.comap tailSplit splitShort eShort.measurable := by
    -- Proof comment: after the second split, the final transition only sees the newly exposed
    -- terminal state.
    ext y s hs
    simp [tailLong, tailSplit, eShort, splitShort, historySuccEquiv_apply, Kernel.comap_apply']
  have hsplitPrefix :
      (finiteDimensional K jPrefixLong hjPrefixLong x).map splitShort =
        (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ κ1 := by
    -- Proof comment: the prefix of the long split law is itself a one-step split law.
    simpa [jPrefixLong, jPrefixShort, splitShort, κ1] using
      (finiteDimensional_map_historySuccEquiv
        (E := E) (K := K) (hMarkov := hMarkov) (j := jPrefixLong)
        (hj := hjPrefixLong) (x := x))
  have hcollapse :
      K hStep2 ∘ₖ κ1 = κDirect := by
    have hκ1 :
        κ1 =
          K hStep1 ∘ₖ
            Kernel.deterministic
              lastPrefixShort (measurable_historyLast (E := E) (n := n)) := by
      rw [Kernel.comp_deterministic_eq_comap]
    -- Proof comment: the last two transition kernels collapse to the direct step by the
    -- Chapman-Kolmogorov consistency hypothesis.
    calc
      K hStep2 ∘ₖ κ1 =
          K hStep2 ∘ₖ
            (K hStep1 ∘ₖ
              Kernel.deterministic
                lastPrefixShort (measurable_historyLast (E := E) (n := n))) := by
              rw [hκ1]
      _ =
          (K hStep2 ∘ₖ K hStep1) ∘ₖ
            Kernel.deterministic
              lastPrefixShort (measurable_historyLast (E := E) (n := n)) := by
              rw [Kernel.comp_assoc]
      _ =
          K hDirect ∘ₖ
            Kernel.deterministic
              lastPrefixShort (measurable_historyLast (E := E) (n := n)) := by
              rw [hConsistent.comp_eq hStep1 hStep2]
      _ = κDirect := by
              rw [Kernel.comp_deterministic_eq_comap]
  have hsplitDelete :
      (finiteDimensional K jDelete hjDelete x).map splitShort =
        (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ κDirect := by
    let jDeletePrefix : Π _ : Finset.Iic n, I := fun i ↦
      jDelete ⟨i.1, Finset.mem_Iic.2
        (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩
    let hjDeletePrefix : StrictMono jDeletePrefix :=
      fun i i' hii' ↦ hjDelete (by simpa using hii')
    have hDeletePrefixChain : jDeletePrefix = jPrefixShort := by
      -- Proof comment: deleting the penultimate coordinate leaves the shorter prefix chain
      -- untouched.
      funext i
      apply congrArg j
      calc
        deleteOneIicEmbedding (n + 1) (Fin.last n).castSucc
            ⟨i.1, Finset.mem_Iic.2
              (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩ =
          ⟨(deleteOneIicEmbedding n (Fin.last n) i).1, Finset.mem_Iic.2
            (Nat.le_trans
              (Finset.mem_Iic.mp (deleteOneIicEmbedding n (Fin.last n) i).2)
              (Nat.le_succ (n + 1)))⟩ := by
                exact deleteOneIicEmbedding_castSucc_prefix (k := Fin.last n) (i := i)
        _ = ⟨i.1, Finset.mem_Iic.2
              (Nat.le_trans
                (Finset.mem_Iic.mp i.2)
                (Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))))⟩ := by
                simp [deleteOneIicEmbedding_last_eq_prefix]
    have hDeleteBase :
        finiteDimensional K jDeletePrefix hjDeletePrefix x =
          finiteDimensional K jPrefixShort hjPrefixShort x := by
      exact finiteDimensional_apply_congr
        (K := K) (hj := hjDeletePrefix) (hj' := hjPrefixShort)
        (hjj' := hDeletePrefixChain) (x := x)
    have hDeleteTail :
        Kernel.comap
            (K (hjDelete (lastIic_lt_succLast n)))
            (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
            (measurable_historyLast (E := E) (n := n)) =
          κDirect := by
      have hDeleteLeft :
          jDelete ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ =
            j ⟨n, Finset.mem_Iic.2 (by omega)⟩ := by
        dsimp [jDelete]
        rw [deleteOneIicEmbedding_castSucc_prefix
          (k := Fin.last n) (i := ⟨n, Finset.mem_Iic.2 le_rfl⟩)]
        simpa [deleteOneIicEmbedding_last_eq_prefix]
      have hDeleteRight :
          jDelete ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ =
            j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ := by
        dsimp [jDelete]
        rw [deleteOneIicEmbedding_preserves_last (k := Fin.last n)]
      have hDelete' :
          j ⟨n, Finset.mem_Iic.2 (by omega)⟩ <
            j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ := by
        rw [← hDeleteLeft, ← hDeleteRight]
        exact hjDelete (lastIic_lt_succLast n)
      have hStep : hDelete' = hDirect := by
        apply Subsingleton.elim
      ext y s hs
      have hTerm :
          (K hDelete') (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s =
            (K hDirect) (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s := by
        simpa using congrArg
          (fun hlt ↦ K hlt (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) s) hStep
      simp only [κDirect, lastPrefixShort, Kernel.comap_apply']
      convert hTerm using 1
      simp [hDeleteLeft, hDeleteRight]
    -- Proof comment: the deleted chain has the same split prefix law and the direct tail step.
    calc
      (finiteDimensional K jDelete hjDelete x).map splitShort =
          (finiteDimensional K
              jDeletePrefix hjDeletePrefix x) ⊗ₘ
            Kernel.comap
              (K (hjDelete (lastIic_lt_succLast n)))
              (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
              (measurable_historyLast (E := E) (n := n)) := by
                simpa [jDeletePrefix, hjDeletePrefix, splitShort] using
                  (finiteDimensional_map_historySuccEquiv
                    (E := E) (K := K) (hMarkov := hMarkov) (j := jDelete)
                    (hj := hjDelete) (x := x))
      _ =
          (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ
            Kernel.comap
              (K (hjDelete (lastIic_lt_succLast n)))
              (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
              (measurable_historyLast (E := E) (n := n)) := by
                rw [hDeleteBase]
      _ =
          (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ κDirect := by
                rw [hDeleteTail]
  have hmapSplit : Measurable (Prod.map splitShort (_root_.id : E → E)) := by
    exact Measurable.prod (eShort.measurable.comp measurable_fst) measurable_snd
  -- Proof comment: compare both measures after the split equivalence on the shortened chain,
  -- rewrite the long side into a triple comp-product, and collapse the middle state.
  rw [← eShort.map_measurableEquiv_injective.eq_iff]
  calc
    ((finiteDimensional K j hj x).map deleteProjection).map splitShort =
        (finiteDimensional K j hj x).map
          (Prod.map deletePrefix _root_.id ∘ splitLong) := by
            simpa [deleteProjection, deletePrefix, splitLong, splitShort] using
              (measure_map_deleteOneIicEmbedding_split_castSucc
                (E := E) (μ := finiteDimensional K j hj x) (Fin.last n))
    _ =
        (finiteDimensional K j hj x).map
          (forgetMiddle ∘ Prod.map splitShort _root_.id ∘ splitLong) := by
            rw [hforgetFn]
    _ =
        (((finiteDimensional K j hj x).map splitLong).map
          (Prod.map splitShort _root_.id)).map forgetMiddle := by
            rw [← Measure.map_map (by fun_prop)]
            · simpa [splitLong] using
                congrArg (Measure.map forgetMiddle)
                  (Measure.map_map hmapSplit eLong.measurable).symm
            · simpa [splitLong] using hmapSplit.comp eLong.measurable
    _ =
        ((((finiteDimensional K jPrefixLong hjPrefixLong x) ⊗ₘ tailLong).map
            (Prod.map splitShort _root_.id)).map forgetMiddle) := by
              rw [finiteDimensional_map_historySuccEquiv
                (E := E) (K := K) (hMarkov := hMarkov) (j := j) (hj := hj) (x := x)]
    _ =
        ((((finiteDimensional K jPrefixLong hjPrefixLong x) ⊗ₘ
            Kernel.comap tailSplit splitShort eShort.measurable).map
              (Prod.map splitShort _root_.id)).map forgetMiddle) := by
              rw [htailLong]
    _ =
        ((((finiteDimensional K jPrefixLong hjPrefixLong x).map splitShort) ⊗ₘ
            tailSplit).map forgetMiddle) := by
              exact congrArg (fun ν : Measure (((Π _ : Finset.Iic n, E) × E) × E) ↦
                ν.map forgetMiddle)
                (compProd_map_base_eq_compProd
                  (μ := finiteDimensional K jPrefixLong hjPrefixLong x)
                  (f := splitShort) (hf := eShort.measurable) (κ := tailSplit))
    _ =
        ((((finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ κ1) ⊗ₘ
            tailSplit).map forgetMiddle) := by
              rw [hsplitPrefix]
    _ =
        (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ
          (K hStep2 ∘ₖ κ1) := by
            rw [compProd_map_forgetMiddle_eq_compProd_comp]
    _ =
        (finiteDimensional K jPrefixShort hjPrefixShort x) ⊗ₘ κDirect := by
            rw [hcollapse]
    _ = (finiteDimensional K jDelete hjDelete x).map splitShort := by
            symm
            exact hsplitDelete

/-- Deleting a positive coordinate from a finite history yields the law along the shortened
chain when the transitions are Markov and satisfy Chapman–Kolmogorov. -/
private theorem finiteDimensional_map_deleteOne
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K)
    (x : E) {n : ℕ}
    (j : Π _ : Finset.Iic (n + 1), I) (hj : StrictMono j) (k : Fin (n + 1)) :
    (finiteDimensional K j hj x).map
        (fun z : Π _ : Finset.Iic (n + 1), E ↦
          fun i : Finset.Iic n ↦ z (deleteOneIicEmbedding n k i)) =
      finiteDimensional K
        (fun i ↦ j (deleteOneIicEmbedding n k i))
        (hj.comp (deleteOneIicEmbedding n k).strictMono) x := by
  induction n with
  | zero =>
      -- Proof comment: with only one positive coordinate, delete-one is exactly the terminal
      -- prefix projection already handled by the sibling theorem.
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simpa using
        (finiteDimensional_map_deleteOneLast
          (E := E) (K := K) (hMarkov := hMarkov) (j := j) (hj := hj) (x := x))
  | succ n ih =>
      cases k using Fin.lastCases with
      | last =>
          -- Proof comment: deleting the final positive coordinate is again the existing prefix
          -- marginal theorem.
          simpa using
            (finiteDimensional_map_deleteOneLast
              (E := E) (K := K) (hMarkov := hMarkov) (j := j) (hj := hj) (x := x))
      | cast k =>
          let deleteProjection :
              (Π _ : Finset.Iic (n + 2), E) → Π _ : Finset.Iic (n + 1), E :=
            fun z i ↦ z (deleteOneIicEmbedding (n + 1) k.castSucc i)
          let deletePrefix :
              (Π _ : Finset.Iic (n + 1), E) → Π _ : Finset.Iic n, E :=
            fun y i ↦ y (deleteOneIicEmbedding n k i)
          let jDelete : Π _ : Finset.Iic (n + 1), I := fun i ↦
            j (deleteOneIicEmbedding (n + 1) k.castSucc i)
          let hjDelete : StrictMono jDelete :=
            hj.comp (deleteOneIicEmbedding (n + 1) k.castSucc).strictMono
          have hdeleteProjection :
              Measurable deleteProjection := by
            refine Measurable.of_eval ?_
            intro i
            exact measurable_pi_apply (deleteOneIicEmbedding (n + 1) k.castSucc i)
          have hdeletePrefix :
              Measurable deletePrefix := by
            exact measurable_deleteOneIicSplitProjection (E := E) k
          -- Proof comment: compare the two measures after splitting the shortened history into
          -- prefix plus terminal state; the easy terminal branches are already closed above.
          apply (historySuccEquiv (E := E) n).map_measurableEquiv_injective
          calc
            ((finiteDimensional K j hj x).map deleteProjection).map
                (historySuccEquiv (E := E) n) =
              (finiteDimensional K j hj x).map
                (Prod.map deletePrefix _root_.id ∘ historySuccEquiv (E := E) (n + 1)) := by
                  simpa [deleteProjection, deletePrefix] using
                    (measure_map_deleteOneIicEmbedding_split_castSucc
                      (E := E) (μ := finiteDimensional K j hj x) k)
            _ =
              (finiteDimensional K jDelete hjDelete x).map
                (historySuccEquiv (E := E) n) := by
                  by_cases hkLast : k = Fin.last n
                  · subst hkLast
                    calc
                      (finiteDimensional K j hj x).map
                          (Prod.map deletePrefix _root_.id ∘
                            historySuccEquiv (E := E) (n + 1)) =
                          ((finiteDimensional K j hj x).map
                              deleteProjection).map
                            (historySuccEquiv (E := E) n) := by
                              symm
                              simpa [deleteProjection, deletePrefix] using
                                (measure_map_deleteOneIicEmbedding_split_castSucc
                                  (E := E)
                                  (μ := finiteDimensional K j hj x)
                                  (Fin.last n))
                      _ =
                          (finiteDimensional K jDelete hjDelete x).map
                            (historySuccEquiv (E := E) n) := by
                              exact congrArg
                                (fun ν : Measure (Π _ : Finset.Iic (n + 1), E) ↦
                                  ν.map (historySuccEquiv (E := E) n))
                                (finiteDimensional_map_deletePenultimate
                                  (I := I) (E := E) (K := K) (hMarkov := hMarkov)
                                  (hConsistent := hConsistent) (x := x) (j := j) (hj := hj))
                  · let jPrefix : Π _ : Finset.Iic (n + 1), I := fun i ↦
                      j ⟨i.1, Finset.mem_Iic.2
                        (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ (n + 1)))⟩
                    let hjPrefix : StrictMono jPrefix :=
                      fun i i' hii' ↦ hj (by simpa using hii')
                    let hLast :
                        j ⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ <
                          j ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ :=
                      hj (show
                        (⟨n + 1, Finset.mem_Iic.2 (by omega)⟩ : Finset.Iic (n + 2)) <
                          ⟨n + 2, Finset.mem_Iic.2 le_rfl⟩ by
                            simpa using Nat.lt_succ_self (n + 1))
                    let tailShort : Kernel (Π _ : Finset.Iic n, E) E :=
                      Kernel.comap (K hLast)
                        (fun z : Π _ : Finset.Iic n, E ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                        (measurable_historyLast (E := E) (n := n))
                    -- Local instance justification (proof-local temporary data): After interior deletion, the terminal transition is still Markov for this pair of times.
                    letI : IsMarkovKernel (K hLast) := hMarkov hLast
                    -- Local instance justification (proof-local temporary data): The product-measure comparison uses s-finiteness of the transition on the shorter history.
                    letI : IsSFiniteKernel tailShort := by
                      dsimp [tailShort]
                      infer_instance
                    -- Local instance justification (proof-local temporary data): The prefix of the longer chain has Markov transitions by the pointwise hypothesis.
                    letI : IsMarkovKernel
                        (finiteDimensional K jPrefix hjPrefix) :=
                      finiteDimensional_isMarkov K hMarkov jPrefix hjPrefix
                    have htail :
                        Kernel.comap
                            (K hLast)
                            (fun z : Π _ : Finset.Iic (n + 1), E ↦
                              z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
                            (measurable_historyLast (E := E) (n := n + 1)) =
                          Kernel.comap tailShort deletePrefix hdeletePrefix := by
                            ext y s hs
                            simp [tailShort, Kernel.comap_apply', deletePrefix,
                              deleteOneIicEmbedding_preserves_prefix_last_of_ne_last
                                (k := k) hkLast]
                    have hsplitDelete :
                        (finiteDimensional K jDelete hjDelete x).map
                            (historySuccEquiv (E := E) n) =
                          (finiteDimensional K
                              (fun i ↦ jPrefix (deleteOneIicEmbedding n k i))
                              (hjPrefix.comp (deleteOneIicEmbedding n k).strictMono) x) ⊗ₘ
                            tailShort := by
                              let jDeletePrefix : Π _ : Finset.Iic n, I := fun i ↦
                                jDelete ⟨i.1, Finset.mem_Iic.2
                                  (Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n))⟩
                              let hjDeletePrefix : StrictMono jDeletePrefix :=
                                fun i i' hii' ↦ hjDelete (by simpa using hii')
                              have hPrefixChain :
                                  jDeletePrefix =
                                    fun i : Finset.Iic n ↦ jPrefix (deleteOneIicEmbedding n k i) := by
                                -- Proof comment: deleting an interior coordinate commutes with
                                -- the split-prefix reindexing on the chain level.
                                funext i
                                simpa [jDelete, jPrefix] using
                                  congrFun
                                    (deleteOneInteriorPrefixChain_eq
                                      (j := j) (k := k)) i
                              have hBase :
                                  finiteDimensional K
                                      jDeletePrefix hjDeletePrefix x =
                                    finiteDimensional K
                                      (fun i ↦ jPrefix (deleteOneIicEmbedding n k i))
                                      (hjPrefix.comp (deleteOneIicEmbedding n k).strictMono) x := by
                                -- Proof comment: the split-prefix finite-dimensional laws agree
                                -- once the prefix chains are identified.
                                exact finiteDimensional_apply_congr
                                  (K := K) (hj := hjDeletePrefix)
                                  (hj' := hjPrefix.comp (deleteOneIicEmbedding n k).strictMono)
                                  (hjj' := hPrefixChain) (x := x)
                              have hTail :
                                  Kernel.comap
                                      (K (hjDelete (lastIic_lt_succLast n)))
                                      (fun z : Π _ : Finset.Iic n, E ↦
                                        z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                                      (measurable_historyLast (E := E) (n := n)) =
                                    tailShort := by
                                -- Proof comment: the final step of the deleted chain is the
                                -- original direct tail step.
                                simpa [tailShort] using
                                  (deleteOneInteriorTailKernel_eq
                                    (E := E) (K := K) (j := j) (hj := hj)
                                    (k := k) hkLast)
                              -- Proof comment: apply the split theorem to `jDelete` and rewrite
                              -- the prefix chain and tail kernel independently.
                              calc
                                (finiteDimensional K jDelete hjDelete x).map
                                    (historySuccEquiv (E := E) n) =
                                  (finiteDimensional K
                                      jDeletePrefix hjDeletePrefix x) ⊗ₘ
                                    Kernel.comap
                                      (K (hjDelete (lastIic_lt_succLast n)))
                                      (fun z : Π _ : Finset.Iic n, E ↦
                                        z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                                      (measurable_historyLast (E := E) (n := n)) := by
                                        simpa [jDeletePrefix, hjDeletePrefix] using
                                          (finiteDimensional_map_historySuccEquiv
                                            (E := E) (K := K) (hMarkov := hMarkov) (j := jDelete)
                                            (hj := hjDelete) (x := x))
                                _ =
                                  (finiteDimensional K
                                      (fun i ↦ jPrefix (deleteOneIicEmbedding n k i))
                                      (hjPrefix.comp (deleteOneIicEmbedding n k).strictMono) x) ⊗ₘ
                                    Kernel.comap
                                      (K (hjDelete (lastIic_lt_succLast n)))
                                      (fun z : Π _ : Finset.Iic n, E ↦
                                        z ⟨n, Finset.mem_Iic.2 le_rfl⟩)
                                      (measurable_historyLast (E := E) (n := n)) := by
                                        rw [hBase]
                                _ =
                                  (finiteDimensional K
                                      (fun i ↦ jPrefix (deleteOneIicEmbedding n k i))
                                      (hjPrefix.comp (deleteOneIicEmbedding n k).strictMono) x) ⊗ₘ
                                    tailShort := by
                                        rw [hTail]
                    calc
                      (finiteDimensional K j hj x).map
                          (Prod.map deletePrefix _root_.id ∘
                            historySuccEquiv (E := E) (n + 1)) =
                          (((finiteDimensional K j hj x).map
                              (historySuccEquiv (E := E) (n + 1))).map
                                (Prod.map deletePrefix _root_.id)) := by
                                  symm
                                  rw [Measure.map_map (by fun_prop)
                                    (historySuccEquiv (E := E) (n + 1)).measurable]
                      _ =
                          (((finiteDimensional K jPrefix hjPrefix x) ⊗ₘ
                              Kernel.comap
                                (K hLast)
                                (fun z : Π _ : Finset.Iic (n + 1), E ↦
                                  z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
                                (measurable_historyLast (E := E) (n := n + 1))).map
                                  (Prod.map deletePrefix _root_.id)) := by
                                    rw [finiteDimensional_map_historySuccEquiv
                                      (E := E) (K := K) (hMarkov := hMarkov) (j := j)
                                      (hj := hj) (x := x)]
                      _ =
                          (((finiteDimensional K jPrefix hjPrefix x) ⊗ₘ
                              Kernel.comap tailShort deletePrefix hdeletePrefix).map
                                (Prod.map deletePrefix _root_.id)) := by
                                  rw [htail]
                      _ =
                          ((finiteDimensional K jPrefix hjPrefix x).map
                              deletePrefix) ⊗ₘ tailShort := by
                                rw [compProd_map_base_eq_compProd
                                  (μ := finiteDimensional K jPrefix hjPrefix x)
                                  (f := deletePrefix) (hf := hdeletePrefix) (κ := tailShort)]
                      _ =
                          (finiteDimensional K
                              (fun i ↦ jPrefix (deleteOneIicEmbedding n k i))
                              (hjPrefix.comp (deleteOneIicEmbedding n k).strictMono) x) ⊗ₘ
                            tailShort := by
                              rw [ih (j := jPrefix) (hj := hjPrefix) (k := k)]
                      _ =
                          (finiteDimensional K jDelete hjDelete x).map
                            (historySuccEquiv (E := E) n) := by
                              symm
                              exact hsplitDelete
            _ =
              (finiteDimensional K
                  (fun i ↦ j (deleteOneIicEmbedding (n + 1) k.castSucc i))
                  (hj.comp (deleteOneIicEmbedding (n + 1) k.castSucc).strictMono) x).map
                (historySuccEquiv (E := E) n) := by
                  rfl

/-- For consistent Markov transitions, restricting the finite-dimensional law to an
increasing subchain that retains index zero gives the law of the subchain. -/
theorem finiteDimensional_map_subchain
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K)
    (x : E) {n m : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j)
    (e : Finset.Iic m ↪o Finset.Iic n)
    (hzero :
      e ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ =
        ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩) :
    (finiteDimensional K j hj x).map
        (fun z : (Π _ : Finset.Iic n, E) ↦ fun i : Finset.Iic m ↦ z (e i)) =
      finiteDimensional K (fun i ↦ j (e i)) (hj.comp e.strictMono) x := by
  have hmn : m ≤ n := by
    have hcard := Fintype.card_le_of_embedding e.toEmbedding
    have hmcard : Fintype.card ↥(Finset.Iic m) = m + 1 := by
      rw [Fintype.card_coe, Nat.card_Iic]
    have hncard : Fintype.card ↥(Finset.Iic n) = n + 1 := by
      rw [Fintype.card_coe, Nat.card_Iic]
    rw [hmcard, hncard] at hcard
    exact Nat.succ_le_succ_iff.mp hcard
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      -- Proof comment: once the unique zero-length subchain is identified with the identity, both
      -- sides are the same measure.
      simpa [orderEmbedding_iic_eq_id e] using
        Measure.map_id (μ := finiteDimensional K j hj x)
  | succ n ih =>
      by_cases hmn_eq : m = n + 1
      · subst hmn_eq
        -- Proof comment: when the subchain has full length, the projection is the identity.
        simpa [orderEmbedding_iic_eq_id e] using
          Measure.map_id (μ := finiteDimensional K j hj x)
      · have hmn' : m ≤ n := by
          exact Nat.le_of_lt_succ (lt_of_le_of_ne hmn hmn_eq)
        rcases factorSubchainThroughDeleteOne hmn' e hzero with ⟨k, e', hfactor, hzero'⟩
        let deleteProjection :
            (Π _ : Finset.Iic (n + 1), E) → Π _ : Finset.Iic n, E :=
          fun z i ↦ z (deleteOneIicEmbedding n k i)
        let subchainProjection :
            (Π _ : Finset.Iic n, E) → Π _ : Finset.Iic m, E :=
          fun z i ↦ z (e' i)
        have hdeleteProjection :
            Measurable deleteProjection := by
          refine Measurable.of_eval ?_
          intro i
          exact measurable_pi_apply (deleteOneIicEmbedding n k i)
        have hsubchainProjection :
            Measurable subchainProjection := by
          refine Measurable.of_eval ?_
          intro i
          exact measurable_pi_apply (e' i)
        have hcomp :
            subchainProjection ∘ deleteProjection =
              (fun z : Π _ : Finset.Iic (n + 1), E ↦
                fun i : Finset.Iic m ↦ z (e i)) := by
          funext z i
          simp [deleteProjection, subchainProjection, hfactor i]
        let jDelete : Π _ : Finset.Iic n, I := fun i ↦ j (deleteOneIicEmbedding n k i)
        let hjDelete : StrictMono jDelete := hj.comp (deleteOneIicEmbedding n k).strictMono
        -- Proof comment: factor the subchain projection into one canonical delete-one map followed
        -- by a shorter bottom-preserving subchain, then recurse on the shorter codomain.
        calc
          (finiteDimensional K j hj x).map
              (fun z : (Π _ : Finset.Iic (n + 1), E) ↦ fun i : Finset.Iic m ↦ z (e i)) =
              ((finiteDimensional K j hj x).map deleteProjection).map
                subchainProjection := by
                  symm
                  rw [Measure.map_map hsubchainProjection hdeleteProjection]
                  exact congrArg
                    (fun f ↦ Measure.map f (finiteDimensional K j hj x)) hcomp
          _ =
              (finiteDimensional K jDelete hjDelete x).map
                subchainProjection := by
                  rw [finiteDimensional_map_deleteOne
                    (I := I) (E := E) (K := K) (hMarkov := hMarkov)
                    (hConsistent := hConsistent) (x := x) (j := j) (hj := hj) (k := k)]
          _ =
              finiteDimensional K
                (fun i ↦ jDelete (e' i)) (hjDelete.comp e'.strictMono) x := by
                  simpa [subchainProjection, jDelete] using
                    ih (m := m) (j := jDelete) (hj := hjDelete) (e := e')
                      (hzero := hzero') hmn'
          _ =
              finiteDimensional K
                (fun i ↦ j (e i)) (hj.comp e.strictMono) x := by
                  have hchain :
                      (fun i : Finset.Iic m ↦ jDelete (e' i)) =
                        (fun i : Finset.Iic m ↦ j (e i)) := by
                    funext i
                    simp [jDelete, hfactor i]
                  simpa [hchain]

end ProbabilityTheory.Kernel
