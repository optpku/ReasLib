/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.LevyProkhorov.Integral
public import ReasLib.Probability.Wasserstein
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the Wasserstein and Lévy–Prokhorov distances

On a second-countable Borel metric space, the square of the Lévy–Prokhorov
distance between two probability measures is bounded above by their extended
1-Wasserstein distance. The proof uses Markov's inequality to bound the mass
that a coupling moves by at least a given distance.

On a bounded complete second-countable Borel metric space, Kantorovich–Rubinstein
duality gives the reverse estimate. The 1-Wasserstein distance is at most the
Lévy–Prokhorov distance multiplied by one plus the diameter of the space.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

noncomputable section

universe u

namespace ProbabilityTheory

section

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
variable [SecondCountableTopology E]

/-- A coupling whose first transport moment is strictly less than `r ^ 2` for
`0 < r` bounds the Lévy–Prokhorov distance between its marginals by `r`. -/
public lemma levyProkhorovDist_le_of_couplingCost_lt_sq
    {P Q : ProbabilityMeasure E} {π : ProbabilityMeasure (E × E)} {r : ℝ}
    (hr : 0 < r) (hπ : IsCoupling π P Q)
    (hcost :
      ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2) ∂(π : Measure (E × E)) <
        ENNReal.ofReal (r ^ 2)) :
    levyProkhorovDist (P : Measure E) (Q : Measure E) ≤ r := by
  -- Control every measurable set through the coupling and a Markov tail bound.
  refine levyProkhorovDist_le_of_forall_le (P : Measure E) (Q : Measure E) hr.le ?_
  intro ε B hε B_mble
  let bad : Set (E × E) := {z | r ≤ dist z.1 z.2}
  have hdist_meas : Measurable (fun z : E × E ↦ dist z.1 z.2) :=
    (continuous_fst.dist continuous_snd).measurable
  have hsubset : Prod.fst ⁻¹' B ⊆ Prod.snd ⁻¹' Metric.thickening ε B ∪ bad := by
    intro z hz
    by_cases hzthick : z.2 ∈ Metric.thickening ε B
    · exact Or.inl hzthick
    · right
      have hzB : z.1 ∈ B := hz
      have hdist : ε ≤ dist z.2 z.1 := by
        by_contra hlt
        have hlt' : dist z.2 z.1 < ε := by linarith
        exact hzthick <| Metric.mem_thickening_iff.mpr ⟨z.1, hzB, hlt'⟩
      rw [dist_comm] at hdist
      exact hε.le.trans hdist
  have hfst :
      (π : Measure (E × E)) (Prod.fst ⁻¹' B) = (P : Measure E) B := by
    calc
      (π : Measure (E × E)) (Prod.fst ⁻¹' B) = (π : Measure (E × E)).fst B := by
        rw [Measure.fst_apply B_mble]
      _ = (P : Measure E) B := by
        simpa using congrArg (fun μ : Measure E ↦ μ B) hπ.1
  have hsnd :
      (π : Measure (E × E)) (Prod.snd ⁻¹' Metric.thickening ε B) =
        (Q : Measure E) (Metric.thickening ε B) := by
    calc
      (π : Measure (E × E)) (Prod.snd ⁻¹' Metric.thickening ε B) =
          (π : Measure (E × E)).snd (Metric.thickening ε B) := by
        rw [Measure.snd_apply Metric.isOpen_thickening.measurableSet]
      _ = (Q : Measure E) (Metric.thickening ε B) := by
        simpa using congrArg (fun μ : Measure E ↦ μ (Metric.thickening ε B)) hπ.2
  have hmeasCost :
      Measurable (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2)) := by
    exact hdist_meas.ennreal_ofReal
  have hmarkov :
      ENNReal.ofReal r * (π : Measure (E × E)) bad ≤
        ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2) ∂(π : Measure (E × E)) := by
    have hbad : {z : E × E | ENNReal.ofReal r ≤ ENNReal.ofReal (dist z.1 z.2)} = bad := by
      ext z
      exact ENNReal.ofReal_le_ofReal_iff dist_nonneg
    rw [← hbad]
    exact MeasureTheory.mul_meas_ge_le_lintegral hmeasCost (ENNReal.ofReal r)
  have hbad_lt : (π : Measure (E × E)) bad < ENNReal.ofReal r := by
    have hr_ne_zero : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    have hmul_lt :
        ENNReal.ofReal r * (π : Measure (E × E)) bad <
          ENNReal.ofReal r * ENNReal.ofReal r := by
      refine lt_of_le_of_lt hmarkov ?_
      rw [← pow_two, ← ENNReal.ofReal_pow hr.le]
      exact hcost
    exact (ENNReal.mul_lt_mul_iff_right hr_ne_zero ENNReal.ofReal_ne_top).1 hmul_lt
  -- Rewrite the marginal bounds through `π` and absorb the bad set by Markov.
  calc
    (P : Measure E) B = (π : Measure (E × E)) (Prod.fst ⁻¹' B) := hfst.symm
    _ ≤ (π : Measure (E × E)) (Prod.snd ⁻¹' Metric.thickening ε B) + (π : Measure (E × E)) bad :=
      (measure_mono hsubset).trans <| measure_union_le _ _
    _ = (Q : Measure E) (Metric.thickening ε B) + (π : Measure (E × E)) bad := by rw [hsnd]
    _ ≤ (Q : Measure E) (Metric.thickening ε B) + ENNReal.ofReal r :=
      add_le_add_right hbad_lt.le _
    _ ≤ (Q : Measure E) (Metric.thickening ε B) + ENNReal.ofReal ε :=
      add_le_add_right (ENNReal.ofReal_le_ofReal hε.le) _

/-- If the extended Wasserstein distance is strictly less than `r ^ 2` for
`0 < r`, then the Lévy–Prokhorov distance is at most `r`. -/
public lemma levyProkhorovDist_le_of_wassersteinDistance_lt_sq
    {P Q : ProbabilityMeasure E} {r : ℝ} (hr : 0 < r)
    (hw : wassersteinDistance P Q < ENNReal.ofReal (r ^ 2)) :
    levyProkhorovDist (P : Measure E) (Q : Measure E) ≤ r := by
  -- Unpack one coupling witness from the defining `sInf`.
  rw [wassersteinDistance] at hw
  obtain ⟨_, ⟨π, rfl⟩, hc_lt⟩ := sInf_lt_iff.mp hw
  exact levyProkhorovDist_le_of_couplingCost_lt_sq hr π.property hc_lt

-- A strict upper bound on the cost yields a coupling witness without assuming attainment.
-- Apply the coupling estimate at an intermediate radius to obtain the squared bound.
/-- The Lévy–Prokhorov distance between two probability measures on a second-countable
Borel metric space is bounded by the square root of the extended Wasserstein distance.
This states the equivalent squared bound in `ℝ≥0∞`. -/
public theorem levyProkhorovDist_sq_le_wassersteinDistance
    (P Q : ProbabilityMeasure E) :
    ENNReal.ofReal (levyProkhorovDist (P : Measure E) (Q : Measure E)) ^ (2 : ℕ) ≤
      wassersteinDistance P Q := by
  by_cases hzero : levyProkhorovDist (P : Measure E) (Q : Measure E) = 0
  · -- The zero-distance case is immediate.
    simp [hzero]
  -- Otherwise, argue by contradiction and choose an intermediate radius.
  set d := levyProkhorovDist (P : Measure E) (Q : Measure E)
  have hd_nonneg : 0 ≤ d := by
    simp [d, MeasureTheory.levyProkhorovDist]
  have hd_ne_zero : d ≠ 0 := by
    simpa [d] using hzero
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg hd_ne_zero.symm
  by_contra h
  have hsq : ¬ ENNReal.ofReal (d ^ 2) ≤ wassersteinDistance P Q := by
    simpa only [ENNReal.ofReal_pow hd_nonneg] using h
  have hw_lt : wassersteinDistance P Q < ENNReal.ofReal (d ^ 2) := lt_of_not_ge hsq
  have hw_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact ne_of_lt (lt_of_lt_of_le hw_lt le_top)
  set w := (wassersteinDistance P Q).toReal with hwdef
  have hw_nonneg : 0 ≤ w := by
    rw [hwdef]
    exact ENNReal.toReal_nonneg
  have hw_real_lt : w < d ^ 2 := by
    have htoReal :
        (wassersteinDistance P Q).toReal < (ENNReal.ofReal (d ^ 2)).toReal := by
      exact (ENNReal.toReal_lt_toReal hw_ne_top ENNReal.ofReal_ne_top).2 hw_lt
    simpa [hwdef, ENNReal.toReal_ofReal, sq_nonneg d] using htoReal
  set r := (Real.sqrt w + d) / 2 with hrdef
  have hsqrt_lt_d : Real.sqrt w < d := by
    exact (Real.sqrt_lt' hd_pos).2 hw_real_lt
  have hr_pos : 0 < r := by
    rw [hrdef]
    nlinarith [Real.sqrt_nonneg w, hd_pos]
  have hr_lt_d : r < d := by
    rw [hrdef]
    nlinarith [hsqrt_lt_d]
  have hsqrt_lt_r : Real.sqrt w < r := by
    rw [hrdef]
    nlinarith [hsqrt_lt_d]
  have hw_lt_rsq : wassersteinDistance P Q < ENNReal.ofReal (r ^ 2) := by
    have hw_real_lt_rsq : w < r ^ 2 := by
      exact (Real.sqrt_lt' hr_pos).1 hsqrt_lt_r
    have hlt_ofReal : ENNReal.ofReal w < ENNReal.ofReal (r ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hw_nonneg).2 hw_real_lt_rsq
    simpa [hwdef, ENNReal.ofReal_toReal hw_ne_top] using hlt_ofReal
  have hle : d ≤ r := levyProkhorovDist_le_of_wassersteinDistance_lt_sq hr_pos hw_lt_rsq
  exact not_lt_of_ge hle hr_lt_d

end

section

variable {E : Type u} [MetricSpace E] [BoundedSpace E]

/-- Subtracting the infimum of the range of a bounded `1`-Lipschitz test preserves its
Lipschitz bound, makes it nonnegative, and bounds its norm by the diameter of the space. -/
private lemma normalizedLipschitzTest_bounds
    (f : BoundedContinuousFunction E ℝ) (hf : LipschitzWith 1 f) :
    let c : ℝ := sInf (Set.range f)
    let g : BoundedContinuousFunction E ℝ := f - BoundedContinuousFunction.const E c
    LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x) ∧ ‖g‖ ≤ Metric.diam (Set.univ : Set E) := by
  let c : ℝ := sInf (Set.range f)
  let g : BoundedContinuousFunction E ℝ := f - BoundedContinuousFunction.const E c
  have h_range_f_bdd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ?_
    refine ⟨‖f‖, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact BoundedContinuousFunction.norm_coe_le_norm f x
  have hLip_g : LipschitzWith 1 g := by
    -- Proof comment: subtracting a constant does not change pairwise differences.
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hcancel : g x - g y = f x - f y := by
      change (f x - c) - (f y - c) = f x - f y
      ring
    simpa only [Real.dist_eq, hcancel] using hf.dist_le_mul x y
  have h_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    -- Proof comment: `c = sInf (Set.range f)` is a lower bound for the range of `f`.
    have hc_le : c ≤ f x := by
      exact csInf_le h_range_f_bdd.bddBelow (show f x ∈ Set.range f by exact ⟨x, rfl⟩)
    change 0 ≤ f x - c
    exact sub_nonneg.mpr hc_le
  have h_range_bdd : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ?_
    refine ⟨‖g‖, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact BoundedContinuousFunction.norm_coe_le_norm g x
  have hsInf_nonneg : 0 ≤ sInf (Set.range g) := by
    refine Real.sInf_nonneg ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact h_nonneg x
  have hsInf_nonpos : sInf (Set.range g) ≤ 0 := by
    -- Proof comment: points of the range of `f` can approach its infimum arbitrarily closely, so
    -- the shifted range of `g` approaches `0` from above.
    by_cases hE : Nonempty E
    · obtain ⟨x₀⟩ := hE
      apply le_of_forall_pos_le_add
      intro ε hε
      have h_range_nonempty : (Set.range f).Nonempty := ⟨f x₀, ⟨x₀, rfl⟩⟩
      rcases Real.lt_sInf_add_pos h_range_nonempty hε with ⟨y, hy_mem, hy⟩
      rcases hy_mem with ⟨x, rfl⟩
      have hxε : g x < ε := by
        change f x - c < ε
        exact sub_lt_iff_lt_add'.mpr hy
      have hcs : sInf (Set.range g) ≤ g x := by
        exact csInf_le h_range_bdd.bddBelow (show g x ∈ Set.range g by exact ⟨x, rfl⟩)
      simpa using hcs.trans hxε.le
    · have h_range : Set.range g = ∅ := by
        ext y
        constructor
        · intro hy
          rcases hy with ⟨x, rfl⟩
          exact (hE ⟨x⟩).elim
        · intro hy
          cases hy
      simp [h_range]
  have hsInf_eq : sInf (Set.range g) = 0 := le_antisymm hsInf_nonpos hsInf_nonneg
  have h_diam_range :
      Metric.diam (Set.range g) ≤ Metric.diam (Set.univ : Set E) := by
    have h_univ_bdd : Bornology.IsBounded (Set.univ : Set E) :=
      Bornology.isBounded_univ.2 inferInstance
    simpa [Set.image_univ] using hLip_g.diam_image_le (Set.univ : Set E) h_univ_bdd
  have h_norm_bound : ‖g‖ ≤ Metric.diam (Set.univ : Set E) := by
    refine (BoundedContinuousFunction.norm_le Metric.diam_nonneg).2 ?_
    intro x
    -- Proof comment: every function value lies between the infimum and supremum of the shifted
    -- range, and the infimum is `0`.
    have hx_mem : g x ∈ Set.range g := ⟨x, rfl⟩
    have hx_le_sSup : g x ≤ sSup (Set.range g) := (h_range_bdd.subset_Icc_sInf_sSup hx_mem).2
    have hsSup_le_diam : sSup (Set.range g) ≤ Metric.diam (Set.range g) := by
      rw [Real.diam_eq h_range_bdd, hsInf_eq]
      linarith
    have hx_le_diam : g x ≤ Metric.diam (Set.univ : Set E) := by
      calc
        g x ≤ sSup (Set.range g) := hx_le_sSup
        _ ≤ Metric.diam (Set.range g) := hsSup_le_diam
        _ ≤ Metric.diam (Set.univ : Set E) := h_diam_range
    simpa [Real.norm_eq_abs, abs_of_nonneg (h_nonneg x)] using hx_le_diam
  exact ⟨hLip_g, h_nonneg, h_norm_bound⟩

end

section

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
variable [CompleteSpace E] [SecondCountableTopology E] [BoundedSpace E]

-- Kantorovich–Rubinstein duality reduces the bound to normalized Lipschitz tests.
-- Apply the expectation estimate at radii decreasing to the Lévy–Prokhorov distance.
/-- On a bounded complete second-countable Borel metric space, the extended Wasserstein
distance is at most the Lévy–Prokhorov distance multiplied by one plus the diameter
of the space. -/
public theorem wassersteinDistance_le_diam_add_one_mul_levyProkhorovDist
    (P Q : ProbabilityMeasure E) :
    wassersteinDistance P Q ≤
      ENNReal.ofReal
        ((Metric.diam (Set.univ : Set E) + 1) *
          levyProkhorovDist (P : Measure E) (Q : Measure E)) := by
  rw [wassersteinDistance_eq_sSup_boundedContinuous_lipschitz]
  refine ENNReal.ofReal_le_ofReal ?_
  let C : ℝ := Metric.diam (Set.univ : Set E) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith [Metric.diam_nonneg (s := (Set.univ : Set E))]
  have hLP_nonneg : 0 ≤ levyProkhorovDist (P : Measure E) (Q : Measure E) := by
    simp [MeasureTheory.levyProkhorovDist]
  -- Proof comment: after dualizing Wasserstein, bound each `1`-Lipschitz witness by first
  -- normalizing it and then applying the quantitative Lévy--Prokhorov estimate.
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  refine Real.sSup_le ?_ ?_
  · intro r hr
    rcases hr with ⟨f, hf, rfl⟩
    let c : ℝ := sInf (Set.range f)
    let g : BoundedContinuousFunction E ℝ := f - BoundedContinuousFunction.const E c
    have hg_bounds :
        LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x) ∧ ‖g‖ ≤ Metric.diam (Set.univ : Set E) := by
      simpa [c, g] using normalizedLipschitzTest_bounds (E := E) f hf
    rcases hg_bounds with ⟨hgLip, hgNonneg, hgNorm⟩
    have hPg :
        ∫ x, g x ∂(P : Measure E) = ∫ x, f x ∂(P : Measure E) - c := by
      simpa [g, c, sub_eq_add_neg, probReal_univ] using
        (f.integral_add_const (μ := (P : Measure E)) (-c))
    have hQg :
        ∫ x, g x ∂(Q : Measure E) = ∫ x, f x ∂(Q : Measure E) - c := by
      simpa [g, c, sub_eq_add_neg, probReal_univ] using
        (f.integral_add_const (μ := (Q : Measure E)) (-c))
    have hdiff :
        ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) =
          ∫ x, g x ∂(P : Measure E) - ∫ x, g x ∂(Q : Measure E) := by
      linarith
    have hδ :
        levyProkhorovDist (P : Measure E) (Q : Measure E) <
          levyProkhorovDist (P : Measure E) (Q : Measure E) + ε / C := by
      have : 0 < ε / C := by positivity
      linarith
    have hbound :=
      integral_le_add_mul_of_levyProkhorovDist_lt
        (P := P) (Q := Q) (g := g) (M := Metric.diam (Set.univ : Set E))
        hgLip hgNonneg hgNorm hδ
    have hmain :
        ∫ x, g x ∂(P : Measure E) - ∫ x, g x ∂(Q : Measure E) ≤
          (Metric.diam (Set.univ : Set E) + 1) *
            (levyProkhorovDist (P : Measure E) (Q : Measure E) + ε / C) := by
      linarith
    calc
      ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)
        = ∫ x, g x ∂(P : Measure E) - ∫ x, g x ∂(Q : Measure E) := hdiff
      _ ≤ (Metric.diam (Set.univ : Set E) + 1) *
            (levyProkhorovDist (P : Measure E) (Q : Measure E) + ε / C) := hmain
      _ = C * levyProkhorovDist (P : Measure E) (Q : Measure E) + ε := by
        change C * (_ + ε / C) = C * _ + ε
        rw [mul_add, mul_div_cancel₀ _ hC_pos.ne']
  · have : 0 ≤ ε := hε.le
    positivity

end

end ProbabilityTheory
