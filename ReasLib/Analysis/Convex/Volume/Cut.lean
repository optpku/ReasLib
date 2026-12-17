/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.Grid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutting two bounded sets in the same proportion

The coordinate distribution has no atoms. Its continuity lets us make a
second cut in exactly the proportion specified by the first one.
-/

public section

noncomputable section

open Set MeasureTheory BoxIntegral
open scoped ENNReal Topology

namespace BrunnMinkowski

variable {ι : Type*} [Fintype ι]

open Filter

variable {s t : Finset (ι × ℝ)} {A B C : Set (ι → ℝ)}

/-- A coordinate cut of a finite-volume set varies continuously in volume. -/
theorem continuous_left_mass (hA : volume A ≠ ⊤) (i : ι) :
    Continuous fun c : ℝ => volume.real (A ∩ {x | x i ≤ c}) := by
  let μ := (volume : Measure (ι → ℝ)).restrict A
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hA
  let f : ℝ → (ι → ℝ) → ℝ := fun c => {x : ι → ℝ | x i ≤ c}.indicator 1
  have hm (c : ℝ) : MeasurableSet {x : ι → ℝ | x i ≤ c} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have he (c : ℝ) : volume.real (A ∩ {x | x i ≤ c}) = ∫ x, f c x ∂μ := by
    dsimp only [f]
    rw [integral_indicator_one (hm c)]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply (hm c), inter_comm]
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun c =>
    tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const _) ?_
  · exact Eventually.of_forall fun d =>
      (stronglyMeasurable_const.indicator (hm d)).aestronglyMeasurable
  · exact Eventually.of_forall fun d => Eventually.of_forall fun x => by
      by_cases hx : x i ≤ d <;> simp [f, hx]
  · have hn : ∀ᵐ x : ι → ℝ ∂μ, x i ≠ c :=
      ae_restrict_of_ae (Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) i c)
    filter_upwards [hn] with x hxc
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hxc with h | h
    · filter_upwards [lt_mem_nhds h] with d hd
      simp [f, h.le, hd.le]
    · filter_upwards [gt_mem_nhds h] with d hd
      simp [f, h.not_ge, hd.not_ge]

theorem split_mass (hA : volume A ≠ ⊤) (i : ι) (c : ℝ) :
    volume.real (A ∩ {x | x i ≤ c}) + volume.real (A ∩ {x | c < x i}) =
    volume.real A := by
  have he : A ∩ {x | c < x i} = A \ {x | x i ≤ c} := by
    ext x
    simp
  rw [he, measureReal_inter_add_sdiff (measurableSet_le (measurable_pi_apply _) measurable_const) hA]

theorem Grid.cut_mass (g : Grid s A) (hA : volume A ≠ ⊤) (i : ι) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (volume.real A)) :
    ∃ c : ℝ, volume.real (A ∩ {x | x i ≤ c}) = d := by
  obtain ⟨I, hI, _⟩ := g
  cases I with
  | bot =>
    have he : A = ∅ := subset_empty_iff.mp hI
    simp only [he, measureReal_empty, Icc_self, mem_singleton_iff] at hd
    exact ⟨0, by simp [he, hd]⟩
  | coe I =>
    have hl : A ∩ {x | x i ≤ I.lower i} = ∅ := by
      refine subset_empty_iff.mp fun x hx => ?_
      exact ((hI hx.1 i).1.not_ge hx.2).elim
    have hu : A ∩ {x | x i ≤ I.upper i} = A :=
      inter_eq_self_of_subset_left fun x hx => (hI hx i).2
    exact intermediate_value_univ _ _ (continuous_left_mass hA i)
      (show d ∈ Icc (volume.real (A ∩ {x | x i ≤ I.lower i}))
          (volume.real (A ∩ {x | x i ≤ I.upper i})) by
        rwa [hl, hu, measureReal_empty])

end BrunnMinkowski
