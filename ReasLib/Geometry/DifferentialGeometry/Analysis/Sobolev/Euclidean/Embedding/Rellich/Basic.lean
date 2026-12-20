/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tools.FrechetKolmogorov
import ReasLib.MeasureTheory.Function.LpConvergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

/-!
# Compactness in Euclidean Sobolev spaces

A smooth translation estimate passes to the zero extension of a Sobolev
function using simultaneous convergence of the functions and their gradients.
The vector and higher-order versions use one common finite extraction.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace Euclidean

/-- The order-one chart norm can be computed with any weak-gradient witness. -/
theorem wkpNorm_one_of_witness {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (w : DeGiorgi.MemW1pWitness p u Ω) :
    iteratedWeakSobolevNorm 1 p u Ω = eLpNorm u p (volume.restrict Ω) +
      ∑ i : Fin d, eLpNorm (fun x => w.weakGrad x i) p (volume.restrict Ω) := by
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wkpNorm_zero]
  exact eLpNorm_congr_ae (chosenWeakPartialOrZero_ae_eq_of_isWeak hp hΩ w.memW1p
    ((w.weakGrad_component_memLp i).locallyIntegrable hp) (w.isWeakGrad i))

end Euclidean

theorem eLpNorm_translate_sub_le_gradient
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hg : AEStronglyMeasurable (gradient φ) volume) (h : E) :
    eLpNorm (fun x => φ (x - h) - φ x) p volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (gradient φ) p volume := by
  change eLpNorm ((fun x => φ (x - h)) - φ) p volume ≤ _
  rw [eLpNorm_sub_comm]
  refine (eLpNorm_translate_sub_le_smul_eLpNorm_fderiv hp hp_top hφ h).trans_eq ?_
  simp_rw [← norm_gradient_eq_norm_fderiv]
  rw [eLpNorm_norm _ hg]

/-- The estimate holds for every weak-gradient witness, without choosing
a coordinate presentation of the gradient. -/
theorem eLpNorm_translate_sub_le_of_memW01p
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW01p p u Ω) (hw : DeGiorgi.MemW1pWitness p u Ω) (h : E) :
    eLpNorm (fun x => Ω.indicator u (x - h) - Ω.indicator u x) p volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm hw.weakGrad p (volume.restrict Ω) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨φ, hs, _, _, hf, hg⟩ := hu.exists_tendstoInLp_indicator hΩ hw
  have hleft := ((hf.comp_measurePreserving (measurePreserving_sub_right volume h)).sub hf)
    |>.tendsto_eLpNorm_self
  have hright := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖h‖)
    hg.tendsto_eLpNorm_self (Or.inr ENNReal.ofReal_ne_top)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n =>
    eLpNorm_translate_sub_le_gradient hp hp_top (hs n) (hg.memLpSeq n).aestronglyMeasurable h)

/-- Compactness for a sequence with a bounded weak gradient in the
Euclidean norm. The bound is independent of the number of coordinates. -/
theorem rellich_kondrachov_W01p_seq_of_witness
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : ℕ → E → ℝ} (hu : ∀ n, DeGiorgi.MemW01p p (u n) Ω)
    (hw : ∀ n, DeGiorgi.MemW1pWitness p (u n) Ω) {R : ℝ}
    (hf : ∀ n, eLpNorm (u n) p (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hg : ∀ n, eLpNorm (hw n).weakGrad p (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧
      TendstoInLp p (volume.restrict Ω) (u ∘ φ) v := by
  let U := fun n => Ω.indicator (u n)
  have hm := hΩ.measurableSet.nullMeasurableSet (μ := volume)
  have hU (n : ℕ) : MemLp (U n) p volume :=
    (memLp_indicator_iff_restrict hm).mpr (hw n).memLp
  have hsupport (n : ℕ) (x : E) (hx : x ∉ closure Ω) : U n x = 0 :=
    Set.indicator_of_notMem (fun hxΩ => hx (subset_closure hxΩ)) _
  have hbound (n : ℕ) : eLpNorm (U n) p volume ≤ ENNReal.ofReal R :=
    (eLpNorm_indicator_eq_eLpNorm_restrict hm).trans_le (hf n)
  have htranslate : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => U n (x - h) - U n x) p volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨ε / (max R 0 + 1), by positivity, fun n h hh => ?_⟩
    refine (eLpNorm_translate_sub_le_of_memW01p hp.out hp_top hΩ (hu n) (hw n) h).trans ?_
    refine (mul_le_mul' le_rfl (hg n)).trans ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left ((le_max_left R 0).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)).trans
          ((lt_div_iff₀ (by positivity : 0 < max R 0 + 1)).mp hh).le)
  obtain ⟨φ, hφ, v, hv, ht⟩ := tendsto_subseq_of_uniform_translation_in_Lp
    hp.out hp_top hb.isCompact_closure hU hsupport hbound htranslate
  have htU : TendstoInLp p volume (U ∘ φ) v :=
    tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => hU _, hv, ht⟩
  refine ⟨φ, v, hφ, (htU.mono_measure (Measure.restrict_le_self (s := Ω))).congr
    (fun n => ?_) EventuallyEq.rfl⟩
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  exact Set.indicator_of_mem hx _

theorem rellich_kondrachov_W01p_seq
    {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, DeGiorgi.MemW01p p (u n) Ω)
    {R : ℝ}
    (hu_bdd_fun : ∀ n, eLpNorm (u n) p (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hu_bdd_grad : ∀ n,
      ∑ i : Fin d,
        eLpNorm (fun x => (Classical.choose (hu_mem n).2).weakGrad x i)
          p (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ u_lim : E → ℝ,
        MeasureTheory.MemLp u_lim p (volume.restrict Ω) ∧
        Filter.Tendsto
          (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) p (volume.restrict Ω))
          Filter.atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp_one⟩
  let w := fun n => Classical.choose (hu_mem n).2
  obtain ⟨φ, v, hφ, h⟩ := rellich_kondrachov_W01p_seq_of_witness
    hΩ_open hΩ_bdd hp_top hu_mem w hu_bdd_fun
    (fun n => (eLpNorm_piLp_le_sum hp_one (w n).weakGrad_memLp.aestronglyMeasurable).trans
      (hu_bdd_grad n))
  exact ⟨φ, hφ, v, h.memLp, h.tendsto_eLpNorm⟩

theorem rellich_kondrachov_W01p_seq_smooth
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : ℕ → E → ℝ}
    (hu_smooth : ∀ n, ContDiff ℝ ∞ (u n))
    (hu_support : ∀ n, HasCompactSupport (u n))
    (hu_support_sub : ∀ n, tsupport (u n) ⊆ Ω)
    {R : ℝ}
    (hu_bdd_fun : ∀ n, eLpNorm (u n) p (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hu_bdd_grad : ∀ n,
      ∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) p
          (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u_lim : E → ℝ, MemLp u_lim p (volume.restrict Ω) ∧
        Tendsto (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) p
          (volume.restrict Ω)) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let w : ∀ n, DeGiorgi.MemW1pWitness p (u n) Ω := fun n =>
    (DeGiorgi.MemW1pWitness.ofContDiffHasCompactSupport (hu_smooth n)
      (hu_support n)).restrict hΩ_open (Set.subset_univ _)
  have hm (n : ℕ) : DeGiorgi.MemW01p p (u n) Ω :=
    DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ_open (hu_smooth n)
      (hu_support n) (hu_support_sub n)
  have hg (n : ℕ) : eLpNorm (w n).weakGrad p (volume.restrict Ω) ≤ ENNReal.ofReal R :=
    (eLpNorm_piLp_le_sum hp (w n).weakGrad_memLp.aestronglyMeasurable).trans (hu_bdd_grad n)
  obtain ⟨φ, v, hφ, h⟩ := rellich_kondrachov_W01p_seq_of_witness hΩ_open hΩ_bdd
    hp_top hm w hu_bdd_fun hg
  exact ⟨φ, hφ, v, h.memLp, h.tendsto_eLpNorm⟩

/-- A finite family admitting compactness for each coordinate along
every subsequence admits a common convergent subsequence. The measure may
depend on the coordinate, as for local representatives in different charts. -/
theorem exists_diagonal_extraction_lp {ι α V : Type*} [Finite ι]
    [MeasurableSpace α] [NormedAddCommGroup V] {μ : ι → Measure α} {p : ℝ≥0∞}
    {s : ι → ℕ → α → V}
    (h : ∀ t : ι, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : α → V, MemLp a p (μ t) ∧
        Tendsto (fun n => eLpNorm (s t (ψ (σ n)) - a) p (μ t)) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (a : ι → α → V), StrictMono ψ ∧
      (∀ t, MemLp (a t) p (μ t)) ∧ ∀ t, Tendsto (fun n => eLpNorm (s t (ψ n) - a t) p (μ t))
        atTop (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ T : Finset ι, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ t ∈ T,
      ∃ a : α → V, MemLp a p (μ t) ∧ Tendsto (fun n => eLpNorm (s t (ψ n) - a) p (μ t)) atTop (𝓝 0) by
    obtain ⟨ψ, hψ, hs⟩ := this Finset.univ
    choose a ha hl using fun t => hs t (Finset.mem_univ t)
    exact ⟨ψ, a, hψ, ha, hl⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨ψ, hψ, hs⟩ := ih
    obtain ⟨σ, hσ, hi⟩ := h i ψ hψ
    refine ⟨ψ ∘ σ, hψ.comp hσ, fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi
    obtain ⟨a, ha, hl⟩ := hs t ht
    exact ⟨a, ha, hl.comp hσ.tendsto_atTop⟩

end DifferentialGeometry.Analysis.Sobolev
