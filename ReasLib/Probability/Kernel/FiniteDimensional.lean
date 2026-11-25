module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj

public section

open Finset MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Kernel

universe u v

variable {I : Type u} [Preorder I]
variable {E : Type v} [MeasurableSpace E]

-- These private adapters occur in an exposed construction whose body must reduce after import.
-- Export their bodies under private names to preserve that definitional computation.

set_option backward.privateInPublic true in
private def historyHead {n : ℕ} : (Π _ : Finset.Iic n, E) → E :=
  fun x ↦ x ⟨0, mem_Iic.2 (Nat.zero_le n)⟩

set_option backward.privateInPublic true in
private theorem measurable_historyHead {n : ℕ} :
    Measurable (historyHead : (Π _ : Finset.Iic n, E) → E) := by
  -- Proof comment: the head of the history tuple is a single coordinate projection.
  unfold historyHead
  exact measurable_pi_apply (⟨0, mem_Iic.2 (Nat.zero_le n)⟩ : Finset.Iic n)

set_option backward.privateInPublic true in
private def historyLast {n : ℕ} : (Π _ : Finset.Iic n, E) → E :=
  fun x ↦ x ⟨n, mem_Iic.2 le_rfl⟩

set_option backward.privateInPublic true in
private theorem measurable_historyLast {n : ℕ} :
    Measurable (historyLast : (Π _ : Finset.Iic n, E) → E) := by
  -- Proof comment: the terminal history state is again a coordinate projection.
  unfold historyLast
  exact measurable_pi_apply (⟨n, mem_Iic.2 le_rfl⟩ : Finset.Iic n)

set_option backward.privateInPublic true in
private def initialHistory : E → Π _ : Finset.Iic 0, E :=
  fun x _ ↦ x

set_option backward.privateInPublic true in
private theorem measurable_initialHistory :
    Measurable (initialHistory : E → Π _ : Finset.Iic 0, E) := by
  -- Proof comment: on the singleton index type, the initial history map is coordinatewise `id`.
  unfold initialHistory
  exact measurable_pi_lambda _ fun _ ↦ measurable_id

set_option backward.privateInPublic true in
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
          (measurable_pi_lambda _ fun _ ↦ measurable_id) := by
  unfold finiteDimensional finiteDimensionalHistoryKernels historyLast historyHead initialHistory
  exact Eq.refl _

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

end ProbabilityTheory.Kernel
