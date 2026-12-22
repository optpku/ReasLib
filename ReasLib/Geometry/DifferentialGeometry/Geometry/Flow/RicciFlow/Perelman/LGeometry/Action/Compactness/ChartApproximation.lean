/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Time.Curve.Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Time.H1.Approximation.Density

/-!
# Approximation of chart curves for the regularized action

Uniform convergence of the chart representatives keeps approximants in the
same compact subsets of the chart targets. The flat endpoint construction
also covers a subinterval of length zero.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.Internal

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]

/-- Each chart curve stays in the interior of a compact subset of its chart target. -/
protected theorem exists_chart_compact_buffer
    {m : Nat} (p : Fin m → M) (L : Fin m → Real)
    (u : (i : Fin m) → timeH1 E (L i))
    (htar : ∀ i (r : Icc (0 : Real) (L i)),
      (u i).toFun r.1 ∈ (extChartAt I (p i)).target) :
    ∃ K : Fin m → Set E,
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ (extChartAt I (p i)).target) ∧
      (∀ i (r : Icc (0 : Real) (L i)),
        (u i).toFun r.1 ∈ interior (K i)) := by
  classical
  have hchoice (i : Fin m) : ∃ K : Set E,
      IsCompact K ∧ IsClosed K ∧
      (u i).toFun '' Icc (0 : Real) (L i) ⊆ interior K ∧
      K ⊆ (extChartAt I (p i)).target := by
    apply exists_compact_closed_between
    · exact isCompact_Icc.image_of_continuousOn (u i).continuousOn_toFun
    · exact isOpen_extChartAt_target (I := I) (p i)
    · rintro _ ⟨r, hr, rfl⟩
      exact htar i ⟨r, hr⟩
  choose K hKc _ hinto hKtar using hchoice
  refine ⟨K, hKc, hKtar, ?_⟩
  intro i r
  exact hinto i ⟨r.1, r.2, rfl⟩

omit [InnerProductSpace Real E] [FiniteDimensional Real E] in
/-- Uniform approximations to a compact range in the interior eventually stay in the set. -/
protected theorem eventually_mem_of_tendstoUniformly
    {A : Type*} (f : A → E) (v : Nat → A → E) (K : Set E)
    (hfc : IsCompact (range f)) (hfK : ∀ r, f r ∈ interior K)
    (hv : TendstoUniformly v f atTop) :
    ∀ᶠ n in atTop, ∀ r, v n r ∈ K := by
  obtain ⟨δ, hδ, hthick⟩ :=
    hfc.exists_thickening_subset_open isOpen_interior (by
      rintro _ ⟨r, rfl⟩
      exact hfK r)
  have hclose := (Metric.tendstoUniformly_iff.mp hv) δ hδ
  filter_upwards [hclose] with n hn
  intro r
  apply interior_subset
  apply hthick
  exact Metric.mem_thickening_iff.mpr
    ⟨f r, mem_range_self r, by simpa only [dist_comm] using hn r⟩

omit [FiniteDimensional ℝ E] in
/-- Convergence in the time Sobolev norm gives uniform convergence on the interval. -/
protected theorem tendstoUniformly_of_timeH1
    {L : Real} (v : Nat → timeH1 E L) (u : timeH1 E L)
    (hv : Tendsto v atTop (nhds u)) :
    TendstoUniformly
      (fun n (r : Icc (0 : Real) L) ↦ (v n).toFun r.1)
      (fun r ↦ u.toFun r.1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C : Real := 1 + Real.sqrt L
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hsub : Tendsto (fun n ↦ u - v n) atTop (nhds 0) :=
    by simpa only [sub_self] using (tendsto_const_nhds.sub hv :
      Tendsto (fun n ↦ u - v n) atTop (nhds (u - u)))
  have hnorm : Tendsto (fun n ↦ ‖u - v n‖) atTop (nhds 0) := by
    have h := continuous_norm.tendsto (0 : timeH1 E L) |>.comp hsub
    rw [norm_zero] at h
    exact h.congr' (Eventually.of_forall fun _ ↦ rfl)
  have hsmall : ∀ᶠ n in atTop, ‖u - v n‖ < ε / C :=
    hnorm.eventually (Iio_mem_nhds (div_pos hε hC))
  filter_upwards [hsmall] with n hn
  intro r
  have hfun : (u - v n).toFun r.1 = u.toFun r.1 - (v n).toFun r.1 := by
    rw [sub_eq_add_neg, timeH1.toFun_add u (-v n) r.2]
    have hneg := timeH1.toFun_smul (-1 : Real) (v n) r.2
    simpa only [neg_one_smul, sub_eq_add_neg] using
      congrArg (u.toFun r.1 + ·) hneg
  rw [dist_eq_norm, ← hfun]
  calc
    ‖(u - v n).toFun r.1‖ ≤ C * ‖u - v n‖ :=
      (u - v n).norm_toFun_le_norm r.2
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hn hC
    _ = ε := by field_simp

omit [FiniteDimensional ℝ E] in
/-- Time differentiation is continuous into the derivative space. -/
protected theorem tendsto_timeH1_deriv
    {L : Real} (v : Nat → timeH1 E L) (u : timeH1 E L)
    (hv : Tendsto v atTop (nhds u)) :
    Tendsto (fun n ↦ (v n).deriv) atTop (nhds u.deriv) := by
  exact (((timeH1.timeDeriv E L).continuous.tendsto u).comp hv).congr'
    (Eventually.of_forall fun _ ↦ rfl)

/-- Flat approximations exist also when the time interval degenerates to a point. -/
protected theorem exists_flat_approximation_of_nonneg
    {L : Real} (hL : 0 ≤ L) (u : timeH1 E L) :
    ∃ w : Nat → timeH1 E L, ∃ f : Nat → Real → E,
      (∀ n, ContDiff Real 1 (f n)) ∧
        (∀ n, EqOn (w n).toFun (f n) (Icc (0 : Real) L)) ∧
        (∀ n, f n 0 = u.toFun 0) ∧ (∀ n, f n L = u.toFun L) ∧
        (∀ n, f n =ᶠ[nhds (0 : Real)] fun _ ↦ u.toFun 0) ∧
        (∀ n, f n =ᶠ[nhds L] fun _ ↦ u.toFun L) ∧
        Tendsto w atTop (nhds u) := by
  rcases hL.eq_or_lt with hL0 | hLpos
  · subst L
    refine ⟨fun _ ↦ u, fun _ _ ↦ u.toFun 0, fun _ ↦ contDiff_const, ?_,
      fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, tendsto_const_nhds⟩
    · intro n r hr
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst r
      rfl
    · exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    · exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  · obtain ⟨w, f, hf, hwf, hf0, hfL, hfg0, hfgL, hw, _⟩ :=
      exists_flat_dense hLpos u
    exact ⟨w, f, hf, hwf, hf0, hfL, hfg0, hfgL, hw⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.Internal

end
