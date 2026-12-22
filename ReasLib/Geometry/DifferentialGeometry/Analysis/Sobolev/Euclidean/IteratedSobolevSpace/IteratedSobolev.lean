/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.PositivePartPrelude
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma _root_.DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.euclidean_norm_le_sum_norms (v : E) :
    ‖v‖ ≤ ∑ i : Fin d, ‖v i‖ := by
  classical
  have h_v_sum :
      v = ∑ i : Fin d, EuclideanSpace.single i (v i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [h_v_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp

def chosenWeakPartialOrZero (p : ℝ≥0∞) (i : Fin d) (u : E → ℝ) (Ω : Set E) : E → ℝ := by
  classical
  exact
    if h : DeGiorgi.MemW1p p u Ω then
      fun x => (DeGiorgi.MemW1p.someWitness h).weakGrad x i
    else 0

theorem chosenWeakPartialOrZero_memLp_of_mem
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : DeGiorgi.MemW1p p u Ω) (i : Fin d) :
    MemLp (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω) := by
  classical
  unfold chosenWeakPartialOrZero
  simp only [dite_eq_left h]
  exact (DeGiorgi.MemW1p.someWitness h).weakGrad_component_memLp i

theorem chosenWeakPartialOrZero_isWeakPartial_of_mem
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : DeGiorgi.MemW1p p u Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i (chosenWeakPartialOrZero p i u Ω) u Ω := by
  classical
  unfold chosenWeakPartialOrZero
  simp only [dite_eq_left h]
  exact (DeGiorgi.MemW1p.someWitness h).isWeakGrad i

theorem chosenWeakPartialOrZero_of_not_mem
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (h : ¬ DeGiorgi.MemW1p p u Ω) (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω = 0 := by
  classical
  unfold chosenWeakPartialOrZero
  simp only [dite_eq_right h]

/-- The chosen partial derivative always belongs to Lᵖ. Outside the Sobolev
space the defining fallback is zero. -/
theorem chosenWeakPartialOrZero_memLp {p : ℝ≥0∞} {Ω : Set E} (i : Fin d) (u : E → ℝ) :
    MemLp (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω) := by
  by_cases h : DeGiorgi.MemW1p p u Ω
  · exact chosenWeakPartialOrZero_memLp_of_mem h i
  · rw [chosenWeakPartialOrZero_of_not_mem h i]
    exact MemLp.zero

/-- Uniqueness identifies the selected partial with any locally integrable witness. -/
theorem chosenWeakPartialOrZero_ae_eq_of_isWeak
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) {i : Fin d}
    (hg : LocallyIntegrable g (volume.restrict Ω)) (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω] g :=
  DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu i) hweak
    ((chosenWeakPartialOrZero_memLp_of_mem hu i).locallyIntegrable hp) hg

theorem chosenWeakPartial_smooth_ae_eq
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_W : DeGiorgi.MemW1p p ψ Ω) (i : Fin d) :
    chosenWeakPartialOrZero p i ψ Ω
      =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
  refine chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ_open hψ_W ?_
    (DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ_open (hψ_smooth.of_le (by norm_cast)))
  exact ((hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable
    |>.mono_measure Measure.restrict_le_self

/-- A compactly supported smooth field has its classical partial as selected weak
partial on every open set, even across the boundary of its support. -/
theorem chosenWeakPartial_smooth_compact_ae_eq
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ψ : E → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (i : Fin d) :
    chosenWeakPartialOrZero p i ψ Ω =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
  chosenWeakPartial_smooth_ae_eq hp hΩ hs (DeGiorgi.MemW1p.of_contDiff_hasCompactSupport hΩ hs hc) i

def MemWkp : ℕ → ℝ≥0∞ → (E → ℝ) → Set E → Prop
  | 0,     p, u, Ω => MemLp u p (volume.restrict Ω)
  | k + 1, p, u, Ω =>
      DeGiorgi.MemW1p p u Ω ∧ ∀ i : Fin d, MemWkp k p (chosenWeakPartialOrZero p i u Ω) Ω

@[simp] lemma MemWkp_zero (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    MemWkp (d := d) 0 p u Ω ↔ MemLp u p (volume.restrict Ω) := Iff.rfl

@[simp] lemma MemWkp_succ (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    MemWkp (d := d) (k + 1) p u Ω ↔
      DeGiorgi.MemW1p p u Ω ∧
        ∀ i : Fin d, MemWkp (d := d) k p (chosenWeakPartialOrZero p i u Ω) Ω := Iff.rfl

theorem MemWkp.one_iff_memW1p
    {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E} :
    MemWkp (d := d) 1 p u Ω ↔ DeGiorgi.MemW1p p u Ω := by
  unfold MemWkp
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
  exact chosenWeakPartialOrZero_memLp_of_mem h i

theorem MemWkp.memLp
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) k p u Ω) :
    MemLp u p (volume.restrict Ω) := by
  cases k with
  | zero => exact h
  | succ k =>
      rw [MemWkp_succ] at h
      exact h.1.1

theorem MemWkp.memW1p
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) (k + 1) p u Ω) :
    DeGiorgi.MemW1p p u Ω := by
  rw [MemWkp_succ] at h
  exact h.1

theorem MemWkp.chosenWeakPartial_mem
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) (k + 1) p u Ω) (i : Fin d) :
    MemWkp (d := d) k p (chosenWeakPartialOrZero p i u Ω) Ω := by
  rw [MemWkp_succ] at h
  exact h.2 i

theorem MemWkp.le_succ
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) (k + 1) p u Ω) :
    MemWkp (d := d) k p u Ω := by
  induction k generalizing u with
  | zero =>
      rw [MemWkp_zero]
      exact h.memLp
  | succ k ih =>
      rw [MemWkp_succ] at h ⊢
      refine ⟨h.1, fun i => ?_⟩
      exact ih (h.2 i)

theorem MemWkp.le_of_le
    {k k' : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (hk : k ≤ k') (h : MemWkp (d := d) k' p u Ω) :
    MemWkp (d := d) k p u Ω := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' _hk ih => exact ih h.le_succ

def iterWeakPartial (p : ℝ≥0∞) :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → Set E → (E → ℝ)
  | 0,     _, u, _ => u
  | j + 1, α, u, Ω =>
      iterWeakPartial p j (fun i : Fin j => α i.succ)
        (chosenWeakPartialOrZero p (α 0) u Ω) Ω

@[simp] lemma iterWeakPartial_zero
    (p : ℝ≥0∞) (α : Fin 0 → Fin d) (u : E → ℝ) (Ω : Set E) :
    iterWeakPartial (d := d) p 0 α u Ω = u := rfl

lemma iterWeakPartial_succ
    (p : ℝ≥0∞) (j : ℕ) (α : Fin (j + 1) → Fin d)
    (u : E → ℝ) (Ω : Set E) :
    iterWeakPartial (d := d) p (j + 1) α u Ω =
      iterWeakPartial p j (fun i : Fin j => α i.succ)
        (chosenWeakPartialOrZero p (α 0) u Ω) Ω := rfl

/-- Read an iterated weak partial from the last index instead of the first. -/
theorem iterWeakPartial_succ_last (p : ℝ≥0∞) (j : ℕ) (α : Fin (j + 1) → Fin d)
    (u : E → ℝ) (Ω : Set E) :
    iterWeakPartial p (j + 1) α u Ω =
      chosenWeakPartialOrZero p (α (Fin.last j)) (iterWeakPartial p j (Fin.init α) u Ω) Ω := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [iterWeakPartial_succ, ih, iterWeakPartial_succ]
    rfl

theorem MemWkp.iterWeakPartial_mem
    {k j : ℕ} {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (hu : MemWkp (k + j) p u Ω) (α : Fin j → Fin d) :
    MemWkp k p (iterWeakPartial p j α u Ω) Ω := by
  induction j generalizing u with
  | zero => simpa only [Nat.add_zero, iterWeakPartial_zero] using hu
  | succ j ih =>
    rw [iterWeakPartial_succ]
    exact ih (hu.chosenWeakPartial_mem (α 0)) (fun i => α i.succ)

/-- Iterating the selected partial is always defined on Lᵖ. -/
theorem iterWeakPartial_memLp_of_memLp {m : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (hu : MemLp u p (volume.restrict Ω)) (α : Fin m → Fin d) :
    MemLp (iterWeakPartial p m α u Ω) p (volume.restrict Ω) := by
  cases m with
  | zero => exact hu
  | succ =>
    rw [iterWeakPartial_succ_last]
    exact chosenWeakPartialOrZero_memLp _ _

/-- Recover the full Sobolev order from the derivatives at a fixed order.
No regularity of the intermediate derivatives needs to be supplied separately. -/
theorem MemWkp.of_iterWeakPartial_mem {k m : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (hu : MemWkp m p u Ω) (ht : ∀ α : Fin m → Fin d, MemWkp k p (iterWeakPartial p m α u Ω) Ω) :
    MemWkp (k + m) p u Ω := by
  induction m generalizing u with
  | zero => exact ht Fin.elim0
  | succ m ih =>
    refine (MemWkp_succ ..).mpr ⟨hu.memW1p, fun i => ih (hu.chosenWeakPartial_mem i) ?_⟩
    intro α
    simpa only [iterWeakPartial_succ, Fin.cons_zero, Fin.cons_succ] using ht (Fin.cons i α)

theorem iterWeakPartial_memLp_of_memWkp
    {j : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) j p u Ω) (α : Fin j → Fin d) :
    MemLp (iterWeakPartial (d := d) p j α u Ω) p (volume.restrict Ω) := by
  exact ((show MemWkp (0 + j) p u Ω by simpa using h).iterWeakPartial_mem α).memLp

theorem hasWeakPartialDeriv_congr_ae
    {Ω : Set E} (_hΩ : IsOpen Ω)
    (i : Fin d) {g u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (h : DeGiorgi.HasWeakPartialDeriv i g u Ω) :
    DeGiorgi.HasWeakPartialDeriv i g v Ω := by
  exact h.congr_ae huv Filter.EventuallyEq.rfl

theorem MemW1p_congr_ae
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    DeGiorgi.MemW1p p u Ω ↔ DeGiorgi.MemW1p p v Ω := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (memLp_congr_ae huv).mp h.1
    · intro i
      obtain ⟨g, hg_memLp, hg_weak⟩ := h.2 i
      exact ⟨g, hg_memLp, hasWeakPartialDeriv_congr_ae hΩ i huv hg_weak⟩
  · refine ⟨?_, ?_⟩
    · exact (memLp_congr_ae huv.symm).mp h.1
    · intro i
      obtain ⟨g, hg_memLp, hg_weak⟩ := h.2 i
      exact ⟨g, hg_memLp, hasWeakPartialDeriv_congr_ae hΩ i huv.symm hg_weak⟩

theorem chosenWeakPartialOrZero_ae_congr
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v)
    (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p i v Ω := by
  classical
  by_cases hu : DeGiorgi.MemW1p p u Ω
  · have hv : DeGiorgi.MemW1p p v Ω := (MemW1p_congr_ae hΩ huv).mp hu
    exact chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ hu
      ((chosenWeakPartialOrZero_memLp_of_mem hv i).locallyIntegrable hp)
      ((chosenWeakPartialOrZero_isWeakPartial_of_mem hv i).congr_ae huv.symm Filter.EventuallyEq.rfl)
  · have hv : ¬ DeGiorgi.MemW1p p v Ω := fun hv => hu ((MemW1p_congr_ae hΩ huv).mpr hv)
    rw [chosenWeakPartialOrZero_of_not_mem hu, chosenWeakPartialOrZero_of_not_mem hv]

theorem MemWkp_congr_ae
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    MemWkp (d := d) k p u Ω ↔ MemWkp (d := d) k p v Ω := by
  induction k generalizing u v with
  | zero =>
      simp only [MemWkp_zero]
      exact memLp_congr_ae huv
  | succ k ih =>
      simp only [MemWkp_succ]
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
      · exact (MemW1p_congr_ae hΩ huv).mp h.1
      · intro i
        have hae := chosenWeakPartialOrZero_ae_congr (d := d) hp hΩ huv i
        exact (ih hae).mp (h.2 i)
      · exact (MemW1p_congr_ae hΩ huv).mpr h.1
      · intro i
        have hae := chosenWeakPartialOrZero_ae_congr (d := d) hp hΩ huv.symm i
        exact (ih hae).mp (h.2 i)

theorem MemWkp.of_weakGrad_memWkp
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness p u Ω)
    (hgrad : ∀ i : Fin d, MemWkp k p (fun x => hu.weakGrad x i) Ω) :
    MemWkp (k + 1) p u Ω := by
  rw [MemWkp_succ]
  refine ⟨hu.memW1p, ?_⟩
  intro i
  have hae : chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω]
      (fun x => hu.weakGrad x i) :=
    chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ hu.memW1p
      ((hu.weakGrad_component_memLp i).locallyIntegrable hp) (hu.isWeakGrad i)
  exact (MemWkp_congr_ae hp hΩ hae).mpr (hgrad i)

/-- Smooth fields of compact support have Sobolev regularity of every order
on any open set. There is no zero-trace condition here. -/
theorem MemWkp.of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) {ψ : E → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (k : ℕ) :
    MemWkp k p ψ Ω := by
  induction k generalizing ψ with
  | zero => exact (hs.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  | succ k ih =>
    let hw := (DeGiorgi.MemW1pWitness.ofContDiffHasCompactSupport (p := p) hs hc).restrict
      hΩ (Set.subset_univ Ω)
    refine MemWkp.of_weakGrad_memWkp hp hΩ hw fun i => ?_
    exact ih ((hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
      (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)))

theorem chosenWeakPartialOrZero_ae_zero_on {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V : Set E} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {u : E → ℝ} (hu : u =ᵐ[volume.restrict V] (fun _ => 0)) (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict V] (fun _ => 0) := by
  classical
  by_cases hW : DeGiorgi.MemW1p p u Ω
  · exact (chosenWeakPartialOrZero_isWeakPartial_of_mem hW i).ae_zero_on hV hVΩ
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((chosenWeakPartialOrZero_memLp_of_mem hW i).mono_measure
          (Measure.restrict_mono hVΩ le_rfl)).locallyIntegrable hp)) hu
  · rw [chosenWeakPartialOrZero_of_not_mem hW]
    exact Filter.Eventually.of_forall (fun _ => rfl)

theorem chosenWeakPartialOrZero_ae_zero_of_ae_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu_ae : u =ᵐ[volume.restrict Ω] (fun _ => 0))
    (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω] (fun _ : E => (0 : ℝ)) := by
  exact chosenWeakPartialOrZero_ae_zero_on hp hΩ Set.Subset.rfl hu_ae i

/-- Locality holds for all chosen iterated derivatives, including the zero
value assigned when a weak derivative does not exist globally. -/
theorem iterWeakPartial_ae_zero_on {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V : Set E} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {u : E → ℝ} (hu : u =ᵐ[volume.restrict V] fun _ => 0)
    {j : ℕ} (α : Fin j → Fin d) :
    iterWeakPartial p j α u Ω =ᵐ[volume.restrict V] fun _ => 0 := by
  induction j generalizing u with
  | zero => exact hu
  | succ j ih =>
    exact ih (chosenWeakPartialOrZero_ae_zero_on hp hV hVΩ hu (α 0)) (fun i => α i.succ)

theorem iterWeakPartial_ae_zero_of_input_ae_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (j : ℕ) (α : Fin j → Fin d) {u : E → ℝ}
    (hu : u =ᵐ[volume.restrict Ω] (fun _ => 0)) :
    iterWeakPartial (d := d) p j α u Ω =ᵐ[volume.restrict Ω]
      (fun _ : E => (0 : ℝ)) := by
  exact iterWeakPartial_ae_zero_on hp hΩ Subset.rfl hu α

theorem MemWkp_zero_fun
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) :
    MemWkp (d := d) k p (fun _ : E => (0 : ℝ)) Ω := by
  exact MemWkp.of_contDiff_hasCompactSupport hp hΩ contDiff_const HasCompactSupport.zero k

theorem MemW1p.add
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {u v : E → ℝ}
    (hu : DeGiorgi.MemW1p p u Ω) (hv : DeGiorgi.MemW1p p v Ω) :
    DeGiorgi.MemW1p p (fun x => u x + v x) Ω := by
  exact (hu.someWitness.add_of_one_le hp hv.someWitness).memW1p

theorem chosenWeakPartialOrZero_add_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) (hv : DeGiorgi.MemW1p p v Ω)
    (i : Fin d) :
    chosenWeakPartialOrZero p i (fun x => u x + v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => chosenWeakPartialOrZero p i u Ω x + chosenWeakPartialOrZero p i v Ω x) := by
  exact chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ (MemW1p.add hp hu hv)
    (((chosenWeakPartialOrZero_memLp_of_mem hu i).add
      (chosenWeakPartialOrZero_memLp_of_mem hv i)).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_isWeakPartial_of_mem hu i).add
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hv i)
      (hu.1.locallyIntegrable hp) (hv.1.locallyIntegrable hp)
      ((chosenWeakPartialOrZero_memLp_of_mem hu i).locallyIntegrable hp)
      ((chosenWeakPartialOrZero_memLp_of_mem hv i).locallyIntegrable hp))

theorem MemWkp.add
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : MemWkp (d := d) k p u Ω) (hv : MemWkp (d := d) k p v Ω) :
    MemWkp (d := d) k p (fun x => u x + v x) Ω := by
  induction k generalizing u v with
  | zero =>
      rw [MemWkp_zero] at hu hv ⊢
      exact hu.add hv
  | succ k ih =>
      rw [MemWkp_succ] at hu hv ⊢
      refine ⟨MemW1p.add hp hu.1 hv.1, ?_⟩
      intro i
      have hae := chosenWeakPartialOrZero_add_ae (d := d) hp hΩ hu.1 hv.1 i
      have hSum : MemWkp (d := d) k p
          (fun x => chosenWeakPartialOrZero p i u Ω x + chosenWeakPartialOrZero p i v Ω x) Ω :=
        ih (hu.2 i) (hv.2 i)
      exact (MemWkp_congr_ae (d := d) hp hΩ hae).mpr hSum

theorem MemW1p.const_smul
    {p : ℝ≥0∞} (_hp : 1 ≤ p) {Ω : Set E}
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) (c : ℝ) :
    DeGiorgi.MemW1p p (fun x => c * u x) Ω := by
  exact (hu.someWitness.const_smul c).memW1p

theorem chosenWeakPartialOrZero_const_smul_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) (c : ℝ) (i : Fin d) :
    chosenWeakPartialOrZero p i (fun x => c * u x) Ω
      =ᵐ[volume.restrict Ω] (fun x => c * chosenWeakPartialOrZero p i u Ω x) := by
  exact chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ (MemW1p.const_smul hp hu c)
    (((chosenWeakPartialOrZero_memLp_of_mem hu i).const_mul c).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_isWeakPartial_of_mem hu i).const_smul c)

theorem MemWkp.const_smul
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemWkp (d := d) k p u Ω) (c : ℝ) :
    MemWkp (d := d) k p (fun x => c * u x) Ω := by
  induction k generalizing u with
  | zero =>
      rw [MemWkp_zero] at hu ⊢
      exact hu.const_mul c
  | succ k ih =>
      rw [MemWkp_succ] at hu ⊢
      refine ⟨MemW1p.const_smul hp hu.1 c, ?_⟩
      intro i
      have hae := chosenWeakPartialOrZero_const_smul_ae (d := d) hp hΩ hu.1 c i
      have hScaled : MemWkp (d := d) k p
          (fun x => c * chosenWeakPartialOrZero p i u Ω x) Ω :=
        ih (hu.2 i)
      exact (MemWkp_congr_ae (d := d) hp hΩ hae).mpr hScaled

theorem MemWkp.neg
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemWkp (d := d) k p u Ω) :
    MemWkp (d := d) k p (fun x => - u x) Ω := by
  simpa only [neg_one_mul] using hu.const_smul hp hΩ (-1)

theorem MemWkp.sub
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : MemWkp (d := d) k p u Ω) (hv : MemWkp (d := d) k p v Ω) :
    MemWkp (d := d) k p (fun x => u x - v x) Ω := by
  have hneg := MemWkp.neg (d := d) hp hΩ hv
  have h := MemWkp.add (d := d) hp hΩ hu hneg
  have hEq : (fun x => u x + -v x) = (fun x => u x - v x) := by
    funext x; ring
  rw [hEq] at h
  exact h

def iteratedWeakSobolevNorm (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1),
    ∑ α : Fin j → Fin d,
      eLpNorm (iterWeakPartial (d := d) p j α u Ω) p (volume.restrict Ω)

theorem wkpNorm_eq_sum
    (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    iteratedWeakSobolevNorm (d := d) k p u Ω =
      ∑ j ∈ Finset.range (k + 1),
        ∑ α : Fin j → Fin d,
          eLpNorm (iterWeakPartial (d := d) p j α u Ω) p (volume.restrict Ω) := rfl

theorem wkpNorm_zero
    (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    iteratedWeakSobolevNorm (d := d) 0 p u Ω = eLpNorm u p (volume.restrict Ω) := by
  simp [iteratedWeakSobolevNorm]

/-- Split a string of directions into its first index and its tail. -/
theorem sum_iterWeakPartial_succ {A : Type*} [AddCommMonoid A]
    (F : (E → ℝ) → A) (m : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    ∑ α : Fin (m + 1) → Fin d, F (iterWeakPartial p (m + 1) α u Ω) =
      ∑ i : Fin d, ∑ α : Fin m → Fin d,
        F (iterWeakPartial p m α (chosenWeakPartialOrZero p i u Ω) Ω) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin d)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, iterWeakPartial_succ, Fin.cons_zero, Fin.cons_succ]

theorem wkpNorm_succ_eq_eLpNorm_add_sum_partial
    (k : ℕ) (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) :
    iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω =
      eLpNorm u p (volume.restrict Ω) +
      ∑ i : Fin d,
        iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω := by
  unfold iteratedWeakSobolevNorm
  rw [Finset.sum_range_succ', add_comm]
  simp only [iterWeakPartial_zero, Fintype.sum_unique]
  congr 1
  simp_rw [sum_iterWeakPartial_succ (fun f => eLpNorm f p (volume.restrict Ω))]
  rw [Finset.sum_comm]

/-- Split the Sobolev norm exactly at order m. The lower orders occur once,
and each direction of order m contributes its full order-k norm. -/
theorem wkpNorm_add_eq (k m : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) :
    iteratedWeakSobolevNorm (k + m) p u Ω =
      (∑ j ∈ Finset.range m, ∑ α : Fin j → Fin d,
        eLpNorm (iterWeakPartial p j α u Ω) p (volume.restrict Ω)) +
      ∑ α : Fin m → Fin d, iteratedWeakSobolevNorm k p (iterWeakPartial p m α u Ω) Ω := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, wkpNorm_succ_eq_eLpNorm_add_sum_partial, Finset.sum_range_succ']
    simp only [ih, iterWeakPartial_zero, Fintype.sum_unique, Finset.sum_add_distrib]
    rw [sum_iterWeakPartial_succ (fun f => iteratedWeakSobolevNorm k p f Ω)]
    simp_rw [sum_iterWeakPartial_succ (fun f => eLpNorm f p (volume.restrict Ω))]
    rw [Finset.sum_comm (s := Finset.range m)]
    ac_rfl

/-- The Sobolev norm of any iterated partial costs exactly one order per derivative. -/
theorem wkpNorm_iterWeakPartial_le (k : ℕ) {m : ℕ} {p : ℝ≥0∞} {Ω : Set E}
    (u : E → ℝ) (α : Fin m → Fin d) :
    iteratedWeakSobolevNorm k p (iterWeakPartial p m α u Ω) Ω ≤
      iteratedWeakSobolevNorm (k + m) p u Ω := by
  rw [wkpNorm_add_eq]
  exact le_trans (Finset.single_le_sum (f := fun β =>
    iteratedWeakSobolevNorm k p (iterWeakPartial p m β u Ω) Ω)
    (fun _ _ => zero_le) (Finset.mem_univ α)) le_add_self

lemma wkpNorm_chosenWeakPartial_le_wkpNorm_succ
    (k : ℕ) {p : ℝ≥0∞} {Ω : Set E} (u : E → ℝ) (i : Fin d) :
    iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω := by
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  exact le_trans (Finset.single_le_sum (f := fun j =>
    iteratedWeakSobolevNorm k p (chosenWeakPartialOrZero p j u Ω) Ω)
    (fun _ _ => zero_le) (Finset.mem_univ i)) le_add_self

theorem wkpNorm_zero_fun_zero
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) :
    iteratedWeakSobolevNorm (d := d) k p (fun _ : E => (0 : ℝ)) Ω = 0 := by
  classical
  unfold iteratedWeakSobolevNorm
  refine Finset.sum_eq_zero ?_
  intro j _
  refine Finset.sum_eq_zero ?_
  intro α _
  have h_zero_ae : (fun _ : E => (0 : ℝ)) =ᵐ[volume.restrict Ω] (fun _ => 0) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have h_iter_ae := iterWeakPartial_ae_zero_of_input_ae_zero (d := d)
    (p := p) hp hΩ j α h_zero_ae
  rw [eLpNorm_congr_ae h_iter_ae]
  simp

theorem wkpNorm_lt_top_of_memWkp
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) k p u Ω) :
    iteratedWeakSobolevNorm (d := d) k p u Ω < (⊤ : ℝ≥0∞) := by
  classical
  unfold iteratedWeakSobolevNorm
  refine ENNReal.sum_lt_top.mpr ?_
  intro j hj
  refine ENNReal.sum_lt_top.mpr ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj
    omega
  have h_uWj : MemWkp (d := d) j p u Ω := MemWkp.le_of_le hj_le h
  have h_iter := iterWeakPartial_memLp_of_memWkp (d := d) (p := p) h_uWj α
  exact h_iter.eLpNorm_lt_top

theorem MemWkp.eLpNorm_lt_top
    {k : ℕ} {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (h : MemWkp (d := d) k p u Ω) :
    eLpNorm u p (volume.restrict Ω) < (⊤ : ℝ≥0∞) :=
  h.memLp.eLpNorm_lt_top

theorem iterWeakPartial_ae_congr
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (j : ℕ) (α : Fin j → Fin d) {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    iterWeakPartial (d := d) p j α u Ω
      =ᵐ[volume.restrict Ω] iterWeakPartial (d := d) p j α v Ω := by
  induction j generalizing u v with
  | zero =>
      simpa [iterWeakPartial_zero] using huv
  | succ j ih =>
      rw [iterWeakPartial_succ, iterWeakPartial_succ]
      have h_chosen_ae : chosenWeakPartialOrZero p (α 0) u Ω
          =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p (α 0) v Ω :=
        chosenWeakPartialOrZero_ae_congr (d := d) hp hΩ huv (α 0)
      exact ih (fun i : Fin j => α i.succ) h_chosen_ae

theorem wkpNorm_congr_ae
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    iteratedWeakSobolevNorm (d := d) k p u Ω = iteratedWeakSobolevNorm (d := d) k p v Ω := by
  classical
  unfold iteratedWeakSobolevNorm
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro α _
  have h_iter_ae : iterWeakPartial (d := d) p j α u Ω
      =ᵐ[volume.restrict Ω] iterWeakPartial (d := d) p j α v Ω :=
    iterWeakPartial_ae_congr (d := d) hp hΩ j α huv
  exact eLpNorm_congr_ae h_iter_ae

theorem iterWeakPartial_add_ae
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (α : Fin j → Fin d) {u v : E → ℝ}
    (hu : MemWkp (d := d) j p u Ω) (hv : MemWkp (d := d) j p v Ω) :
    iterWeakPartial (d := d) p j α (fun x => u x + v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => iterWeakPartial (d := d) p j α u Ω x +
        iterWeakPartial (d := d) p j α v Ω x) := by
  induction j generalizing u v with
  | zero =>
      simp only [iterWeakPartial_zero]
      exact Filter.EventuallyEq.rfl
  | succ j ih =>
      rw [iterWeakPartial_succ, iterWeakPartial_succ, iterWeakPartial_succ]
      have h_chosen_ae : chosenWeakPartialOrZero p (α 0) (fun x => u x + v x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => chosenWeakPartialOrZero p (α 0) u Ω x +
            chosenWeakPartialOrZero p (α 0) v Ω x) :=
        chosenWeakPartialOrZero_add_ae (d := d) hp hΩ hu.memW1p hv.memW1p (α 0)
      have h_iter_congr : iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
            (chosenWeakPartialOrZero p (α 0) (fun x => u x + v x) Ω) Ω
          =ᵐ[volume.restrict Ω]
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
            (fun x => chosenWeakPartialOrZero p (α 0) u Ω x +
              chosenWeakPartialOrZero p (α 0) v Ω x) Ω :=
        iterWeakPartial_ae_congr (d := d) hp hΩ j (fun i : Fin j => α i.succ)
          h_chosen_ae
      have h_uW : MemWkp (d := d) j p (chosenWeakPartialOrZero p (α 0) u Ω) Ω :=
        hu.chosenWeakPartial_mem (α 0)
      have h_vW : MemWkp (d := d) j p (chosenWeakPartialOrZero p (α 0) v Ω) Ω :=
        hv.chosenWeakPartial_mem (α 0)
      have h_iter_sum := ih (α := fun i : Fin j => α i.succ) h_uW h_vW
      exact h_iter_congr.trans h_iter_sum

theorem iterWeakPartial_const_smul_ae
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (α : Fin j → Fin d) {u : E → ℝ}
    (hu : MemWkp (d := d) j p u Ω) (c : ℝ) :
    iterWeakPartial (d := d) p j α (fun x => c * u x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => c * iterWeakPartial (d := d) p j α u Ω x) := by
  induction j generalizing u with
  | zero =>
      simp only [iterWeakPartial_zero]
      exact Filter.EventuallyEq.rfl
  | succ j ih =>
      rw [iterWeakPartial_succ, iterWeakPartial_succ]
      have h_chosen_ae : chosenWeakPartialOrZero p (α 0) (fun x => c * u x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => c * chosenWeakPartialOrZero p (α 0) u Ω x) :=
        chosenWeakPartialOrZero_const_smul_ae (d := d) hp hΩ hu.memW1p c (α 0)
      have h_iter_congr :
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero p (α 0) (fun x => c * u x) Ω) Ω
          =ᵐ[volume.restrict Ω]
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (fun x => c * chosenWeakPartialOrZero p (α 0) u Ω x) Ω :=
        iterWeakPartial_ae_congr (d := d) hp hΩ j (fun i : Fin j => α i.succ)
          h_chosen_ae
      have h_uW : MemWkp (d := d) j p (chosenWeakPartialOrZero p (α 0) u Ω) Ω :=
        hu.chosenWeakPartial_mem (α 0)
      have h_iter_smul := ih (α := fun i : Fin j => α i.succ) h_uW
      exact h_iter_congr.trans h_iter_smul

theorem iterWeakPartial_sub_ae
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (β : Fin j → Fin d) {u v : E → ℝ}
    (hu : MemWkp (d := d) j p u Ω) (hv : MemWkp (d := d) j p v Ω) :
    iterWeakPartial (d := d) p j β (fun x => u x - v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => iterWeakPartial (d := d) p j β u Ω x -
        iterWeakPartial (d := d) p j β v Ω x) := by
  have h := iterWeakPartial_const_smul_ae hp hΩ β hv (-1)
  simp only [neg_one_mul] at h
  simp only [sub_eq_add_neg]
  refine (iterWeakPartial_add_ae hp hΩ β hu (hv.neg hp hΩ)).trans ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem wkpNorm_add_le
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ}
    (hu : MemWkp (d := d) k p u Ω) (hv : MemWkp (d := d) k p v Ω) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => u x + v x) Ω ≤
      iteratedWeakSobolevNorm (d := d) k p u Ω + iteratedWeakSobolevNorm (d := d) k p v Ω := by
  classical
  unfold iteratedWeakSobolevNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj; omega
  have h_uWj : MemWkp (d := d) j p u Ω := MemWkp.le_of_le hj_le hu
  have h_vWj : MemWkp (d := d) j p v Ω := MemWkp.le_of_le hj_le hv
  have h_iter_add_ae :=
    iterWeakPartial_add_ae (d := d) hp hΩ α h_uWj h_vWj
  rw [eLpNorm_congr_ae h_iter_add_ae]
  have htriangle :
      eLpNorm (fun x => iterWeakPartial (d := d) p j α u Ω x +
        iterWeakPartial (d := d) p j α v Ω x)
          p (volume.restrict Ω)
      ≤ eLpNorm (iterWeakPartial (d := d) p j α u Ω) p (volume.restrict Ω) +
          eLpNorm (iterWeakPartial (d := d) p j α v Ω) p (volume.restrict Ω) := by
    have h := eLpNorm_add_le (μ := volume.restrict Ω) (p := p)
      (f := iterWeakPartial (d := d) p j α u Ω)
      (g := iterWeakPartial (d := d) p j α v Ω) hp
    have hEq : (iterWeakPartial (d := d) p j α u Ω +
        iterWeakPartial (d := d) p j α v Ω) =
        fun x => iterWeakPartial (d := d) p j α u Ω x +
          iterWeakPartial (d := d) p j α v Ω x := by
      funext x
      simp [Pi.add_apply]
    rw [hEq] at h
    exact h
  exact htriangle

theorem wkpNorm_const_smul
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ}
    (hu : MemWkp (d := d) k p u Ω) (c : ℝ) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => c * u x) Ω =
      ‖c‖ₑ * iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  unfold iteratedWeakSobolevNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj; omega
  have h_uWj : MemWkp (d := d) j p u Ω := MemWkp.le_of_le hj_le hu
  have h_iter_smul_ae :=
    iterWeakPartial_const_smul_ae (d := d) hp hΩ α h_uWj c
  rw [eLpNorm_congr_ae h_iter_smul_ae]
  have heq : (fun x => c * iterWeakPartial (d := d) p j α u Ω x) =
      (c : ℝ) • iterWeakPartial (d := d) p j α u Ω := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heq]
  rw [eLpNorm_const_smul]

theorem MemW1p.mono_set
    {p : ℝ≥0∞} {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) :
    DeGiorgi.MemW1p p u Ω' := by
  refine ⟨?_, ?_⟩
  · exact hu.1.mono_measure (Measure.restrict_mono_set volume hΩΩ')
  · intro i
    obtain ⟨g, hg_memLp, hg_weak⟩ := hu.2 i
    refine ⟨g, ?_, ?_⟩
    · exact hg_memLp.mono_measure (Measure.restrict_mono_set volume hΩΩ')
    · exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ' hΩΩ' hg_weak

theorem chosenWeakPartialOrZero_mono_set_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω) (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω
      =ᵐ[volume.restrict Ω'] chosenWeakPartialOrZero p i u Ω' := by
  classical
  have hu_Ω' : DeGiorgi.MemW1p p u Ω' := MemW1p.mono_set hΩ' hΩΩ' hu
  have hP_Ω := chosenWeakPartialOrZero_isWeakPartial_of_mem hu i
  have hP_Ω' := chosenWeakPartialOrZero_isWeakPartial_of_mem hu_Ω' i
  have hP_Ω_restricted : DeGiorgi.HasWeakPartialDeriv i
      (chosenWeakPartialOrZero p i u Ω) u Ω' :=
    DeGiorgi.HasWeakPartialDeriv.restrict hΩ' hΩΩ' hP_Ω
  have hP_Ω_local : LocallyIntegrable (chosenWeakPartialOrZero p i u Ω)
      (volume.restrict Ω') := by
    have hmem : MeasureTheory.MemLp (chosenWeakPartialOrZero p i u Ω) p
        (volume.restrict Ω) :=
      chosenWeakPartialOrZero_memLp_of_mem hu i
    have hmem' : MeasureTheory.MemLp (chosenWeakPartialOrZero p i u Ω) p
        (volume.restrict Ω') :=
      hmem.mono_measure (Measure.restrict_mono_set volume hΩΩ')
    exact hmem'.locallyIntegrable hp
  have hP_Ω'_local : LocallyIntegrable (chosenWeakPartialOrZero p i u Ω')
      (volume.restrict Ω') :=
    (chosenWeakPartialOrZero_memLp_of_mem hu_Ω' i).locallyIntegrable hp
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ' hP_Ω_restricted hP_Ω'
    hP_Ω_local hP_Ω'_local

theorem MemWkp.mono_set
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : MemWkp (d := d) k p u Ω) :
    MemWkp (d := d) k p u Ω' := by
  induction k generalizing u with
  | zero =>
      rw [MemWkp_zero] at hu ⊢
      exact hu.mono_measure (Measure.restrict_mono_set volume hΩΩ')
  | succ k ih =>
      rw [MemWkp_succ] at hu ⊢
      refine ⟨MemW1p.mono_set hΩ' hΩΩ' hu.1, ?_⟩
      intro i
      have h_partial_Ω' : MemWkp (d := d) k p (chosenWeakPartialOrZero p i u Ω) Ω' :=
        ih (hu.2 i)
      have hae := chosenWeakPartialOrZero_mono_set_ae (d := d) hp hΩ' hΩΩ' hu.1 i
      exact (MemWkp_congr_ae (d := d) hp hΩ' hae).mp h_partial_Ω'

theorem iterWeakPartial_mono_set_ae
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω' ⊆ Ω) (α : Fin j → Fin d)
    {u : E → ℝ} (hu : MemWkp (d := d) j p u Ω) :
    iterWeakPartial (d := d) p j α u Ω
      =ᵐ[volume.restrict Ω'] iterWeakPartial (d := d) p j α u Ω' := by
  induction j generalizing u with
  | zero =>
      simp only [iterWeakPartial_zero]
      exact Filter.EventuallyEq.rfl
  | succ j ih =>
      rw [iterWeakPartial_succ, iterWeakPartial_succ]
      have h_chosen_ae :=
        chosenWeakPartialOrZero_mono_set_ae (d := d) hp hΩ' hΩΩ' hu.memW1p (α 0)
      have h_chosen_mem_Ω : MemWkp (d := d) j p
          (chosenWeakPartialOrZero p (α 0) u Ω) Ω :=
        hu.chosenWeakPartial_mem (α 0)
      have h_iter_mono_Ω' :
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero p (α 0) u Ω) Ω
            =ᵐ[volume.restrict Ω']
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero p (α 0) u Ω) Ω' :=
        ih (fun i : Fin j => α i.succ) h_chosen_mem_Ω
      have h_iter_congr :
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero p (α 0) u Ω) Ω'
            =ᵐ[volume.restrict Ω']
          iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero p (α 0) u Ω') Ω' :=
        iterWeakPartial_ae_congr (d := d) hp hΩ' j (fun i : Fin j => α i.succ)
          h_chosen_ae
      exact h_iter_mono_Ω'.trans h_iter_congr

theorem wkpNorm_mono_set
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω Ω' : Set E}
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω' ⊆ Ω)
    {u : E → ℝ} (hu : MemWkp (d := d) k p u Ω) :
    iteratedWeakSobolevNorm (d := d) k p u Ω' ≤ iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  unfold iteratedWeakSobolevNorm
  refine Finset.sum_le_sum ?_
  intro j hj
  refine Finset.sum_le_sum ?_
  intro α _
  have hj_le : j ≤ k := by
    rw [Finset.mem_range] at hj; omega
  have h_uWj : MemWkp (d := d) j p u Ω := MemWkp.le_of_le hj_le hu
  have h_iter_ae :=
    iterWeakPartial_mono_set_ae (d := d) hp hΩ' hΩΩ' α h_uWj
  rw [← eLpNorm_congr_ae h_iter_ae]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hΩΩ')

theorem wkpNorm_mono_order
    {k k' : ℕ} (hk : k ≤ k') {p : ℝ≥0∞} (u : E → ℝ) (Ω : Set E) :
    iteratedWeakSobolevNorm (d := d) k p u Ω ≤ iteratedWeakSobolevNorm (d := d) k' p u Ω := by
  classical
  unfold iteratedWeakSobolevNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ _
    exact bot_le

theorem eLpNorm_iterWeakPartial_le_wkpNorm
    {k : ℕ} (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E)
    (j₀ : ℕ) (hj₀ : j₀ ≤ k) (β₀ : Fin j₀ → Fin d) :
    eLpNorm (iterWeakPartial (d := d) p j₀ β₀ u Ω) p (volume.restrict Ω) ≤
      iteratedWeakSobolevNorm (d := d) k p u Ω := by
  have h := wkpNorm_iterWeakPartial_le 0 (p := p) (Ω := Ω) u β₀
  rw [wkpNorm_zero, zero_add] at h
  exact h.trans (wkpNorm_mono_order hj₀ u Ω)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
