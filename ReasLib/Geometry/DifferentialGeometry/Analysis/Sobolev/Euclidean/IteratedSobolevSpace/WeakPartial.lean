/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import ReasLib.Analysis.Distribution.WeakDerivative.Divergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Lp.Product

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemWkp.chosenWeakPartial_ae_eq
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu : MemWkp (k + 1) p u Ω)
    {i : Fin d} (hg : LocallyIntegrable g (volume.restrict Ω))
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω] g :=
  chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ hu.memW1p hg hweak

theorem MemWkp.mem_of_hasWeakPartialDeriv
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu : MemWkp (k + 1) p u Ω)
    {i : Fin d} (hg : LocallyIntegrable g (volume.restrict Ω))
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω) :
    MemWkp k p g Ω := by
  exact (MemWkp_congr_ae hp hΩ (hu.chosenWeakPartial_ae_eq hp hΩ hg hweak)).mp
    (hu.chosenWeakPartial_mem i)

theorem chosenWeakPartialOrZero_comm_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemWkp 2 p u Ω) (i j : Fin d) :
    chosenWeakPartialOrZero p j (chosenWeakPartialOrZero p i u Ω) Ω =ᵐ[volume.restrict Ω]
      chosenWeakPartialOrZero p i (chosenWeakPartialOrZero p j u Ω) Ω := by
  have hi := (hu.chosenWeakPartial_mem i).memW1p
  have hj := (hu.chosenWeakPartial_mem j).memW1p
  exact MeasureTheory.ae_eq_of_weak_second_deriv_comm hΩ
    (ae_restrict_mem hΩ.measurableSet) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p j)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hi j)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hj i)
    ((chosenWeakPartialOrZero_memLp_of_mem hi j).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_memLp_of_mem hj i).locallyIntegrable hp)

/-- Commute a weak derivative past a string of derivatives. At each
step the first two derivatives can be exchanged on the original domain. -/
theorem MemWkp.iterWeakPartial_chosen_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {m : ℕ} (hu : MemWkp (m + 1) p u Ω)
    (α : Fin m → Fin d) (i : Fin d) :
    iterWeakPartial p m α (chosenWeakPartialOrZero p i u Ω) Ω =ᵐ[volume.restrict Ω]
      chosenWeakPartialOrZero p i (iterWeakPartial p m α u Ω) Ω := by
  induction m generalizing u with
  | zero => exact Filter.EventuallyEq.rfl
  | succ m ih =>
    rw [iterWeakPartial_succ, iterWeakPartial_succ]
    exact (iterWeakPartial_ae_congr hp hΩ m (fun j => α j.succ)
      (chosenWeakPartialOrZero_comm_ae hp hΩ (hu.le_of_le (by omega)) i (α 0))).trans
      (ih (hu.chosenWeakPartial_mem (α 0)) (fun j => α j.succ))

theorem MemWkp.iterWeakPartial_memW1p {p : ℝ≥0∞} {Ω : Set E}
    {u : E → ℝ} {m : ℕ} (hu : MemWkp (m + 1) p u Ω) (α : Fin m → Fin d) :
    DeGiorgi.MemW1p p (iterWeakPartial p m α u Ω) Ω := by
  rw [Nat.add_comm] at hu
  exact (hu.iterWeakPartial_mem α).memW1p

theorem memWkp_succ_of_hasWeakPartialDeriv
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemLp u p (volume.restrict Ω))
    {g : Fin d → E → ℝ} (hg : ∀ i, MemWkp k p (g i) Ω)
    (hweak : ∀ i, DeGiorgi.HasWeakPartialDeriv i (g i) u Ω) :
    MemWkp (k + 1) p u Ω := by
  have hmem : DeGiorgi.MemW1p p u Ω :=
    ⟨hu, fun i => ⟨g i, (hg i).memLp, hweak i⟩⟩
  refine ⟨hmem, ?_⟩
  intro i
  have hchosen := chosenWeakPartialOrZero_isWeakPartial_of_mem hmem i
  have hchosenLp := chosenWeakPartialOrZero_memLp_of_mem hmem i
  have hae := DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hchosen (hweak i)
    (hchosenLp.locallyIntegrable hp) ((hg i).memLp.locallyIntegrable hp)
  exact (MemWkp_congr_ae hp hΩ hae.symm).mp (hg i)

theorem memWkp_two_of_hasWeakPartialDeriv
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemLp u p (volume.restrict Ω))
    {g : Fin d → E → ℝ} (hg : ∀ i, DeGiorgi.MemW1p p (g i) Ω)
    (hweak : ∀ i, DeGiorgi.HasWeakPartialDeriv i (g i) u Ω) :
    MemWkp 2 p u Ω := by
  exact memWkp_succ_of_hasWeakPartialDeriv hp hΩ hu
    (fun i => MemWkp.one_iff_memW1p.mpr (hg i)) hweak

theorem ae_memWkp_two_of_hasWeakPartialDeriv
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : Z × E → ℝ} (hu : MemLp u p (μ.prod (volume.restrict Ω)))
    {g : Fin d → Z × E → ℝ} (hg : ∀ i, MemLp (g i) p (μ.prod (volume.restrict Ω)))
    {v : Fin d → Fin d → Z × E → ℝ}
    (hv : ∀ i k, MemLp (v i k) p (μ.prod (volume.restrict Ω)))
    (hfirst : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => g i (t, x)) (fun x => u (t, x)) Ω)
    (hsecond : ∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v i k (t, x)) (fun x => g i (t, x)) Ω) :
    ∀ᵐ t ∂μ, MemWkp 2 p (fun x => u (t, x)) Ω := by
  have hslices {f : Z × E → ℝ} (hf : MemLp f p (μ.prod (volume.restrict Ω))) :
      ∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) p (volume.restrict Ω) := by
    by_cases hptop : p = ⊤
    · subst p
      exact hf.prodMk_left_top
    · exact hf.prodMk_left hptop
  have hgLp := ae_all_iff.mpr (fun i => hslices (hg i))
  have hvLp := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => hslices (hv i k)))
  have hfirst' := ae_all_iff.mpr hfirst
  have hsecond' := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hsecond i))
  filter_upwards [hslices hu, hgLp, hvLp, hfirst', hsecond']
    with t hut hgt hvt hft hst
  apply memWkp_two_of_hasWeakPartialDeriv hp hΩ hut (g := fun i x => g i (t, x))
  · intro i
    exact ⟨hgt i, fun k => ⟨fun x => v i k (t, x), hvt i k, hst i k⟩⟩
  · exact hft

end DifferentialGeometry.Analysis.Sobolev.Euclidean
