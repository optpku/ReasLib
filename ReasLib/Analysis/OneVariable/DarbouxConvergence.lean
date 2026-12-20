/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.OneVariable.Darboux
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

/-!
# Uniform convergence of Darboux integrals

A uniform limit of Riemann integrable functions on a closed interval is
Riemann integrable, and the integrals converge to the integral of the limit.
A uniform error bound changes the upper and lower Darboux sums by at most
that bound times the interval length. This estimate controls both the
Darboux gap of the limit and the error in its integral.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 6, Section 6.2.
-/

@[expose] public section


section

open Filter
open scoped Topology BigOperators

noncomputable section

namespace ReasLib

private lemma upperDarbouxSum_le_add_of_le {a b : ℝ} {f g : ℝ → ℝ} {M d : ℝ}
    (P : IntervalPartition a b) (hg : ∀ x ∈ Set.Icc a b, |g x| ≤ M)
    (h : ∀ x ∈ Set.Icc a b, f x ≤ g x + d) :
    upperDarbouxSum f P ≤ upperDarbouxSum g P + d * (b - a) := by
  rw [← P.sum_delta, Finset.mul_sum]
  unfold upperDarbouxSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmono := P.mono.monotone (Fin.castSucc_lt_succ (i := i)).le
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hmono)
  apply csSup_le
  · exact ⟨f (P.points i.castSucc), ⟨_, ⟨le_rfl, hmono⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  apply (h x (P.subinterval_subset i hx)).trans
  refine add_le_add ?_ le_rfl
  refine le_csSup (s := g '' Set.Icc (P.points i.castSucc) (P.points i.succ)) ?_ ⟨x, hx, rfl⟩
  exact ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hg y (P.subinterval_subset i hy))).2⟩

private lemma lowerDarbouxSum_le_add_of_le {a b : ℝ} {f g : ℝ → ℝ} {M d : ℝ}
    (P : IntervalPartition a b) (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (h : ∀ x ∈ Set.Icc a b, f x ≤ g x + d) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum g P + d * (b - a) := by
  rw [← P.sum_delta, Finset.mul_sum]
  unfold lowerDarbouxSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmono := P.mono.monotone (Fin.castSucc_lt_succ (i := i)).le
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hmono)
  apply sub_le_iff_le_add.mp
  apply le_csInf
  · exact ⟨g (P.points i.castSucc), ⟨_, ⟨le_rfl, hmono⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  apply sub_le_iff_le_add.mpr
  refine (csInf_le (s := f '' Set.Icc (P.points i.castSucc) (P.points i.succ))
    ?_ ⟨x, hx, rfl⟩).trans (h x (P.subinterval_subset i hx))
  exact ⟨-M, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hf y (P.subinterval_subset i hy))).1⟩

private lemma darbouxSum_ranges {a b : ℝ} {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    BddAbove (Set.range fun P : IntervalPartition a b => lowerDarbouxSum f P) ∧
      BddBelow (Set.range fun P : IntervalPartition a b => upperDarbouxSum f P) := by
  have bounds (P : IntervalPartition a b) :=
    lower_upper_sum_bounds (fun x hx => (abs_le.mp (h x hx)).1)
      (fun x hx => (abs_le.mp (h x hx)).2) P
  refine ⟨⟨M * (b - a), ?_⟩, ⟨-M * (b - a), ?_⟩⟩
  · rintro _ ⟨P, rfl⟩
    exact (bounds P).2.1.trans (bounds P).2.2
  · rintro _ ⟨P, rfl⟩
    exact (bounds P).1.trans (bounds P).2.1

private lemma exists_small_darboux_gap {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : RiemannIntegrableOn f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IntervalPartition a b, upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
  obtain ⟨P₀⟩ := intervalPartition_nonempty hab
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup
    (s := Set.range fun P => lowerDarbouxSum f P) ⟨_, ⟨P₀, rfl⟩⟩
    (show lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxIntegral f a b by linarith)
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_lt_of_csInf_lt
    (s := Set.range fun P => upperDarbouxSum f P) ⟨_, ⟨P₀, rfl⟩⟩
    (show upperDarbouxIntegral f a b < upperDarbouxIntegral f a b + ε / 2 by linarith)
  obtain ⟨R, hPR, hQR⟩ := intervalPartition_common_refinement P Q
  have h1 := (lower_upper_sum_refinement hf.1 hPR).1
  have h2 := (lower_upper_sum_refinement hf.1 hQR).2
  exact ⟨R, by linarith [hf.2]⟩

/-- The uniform limit on a closed interval of Darboux Riemann integrable
functions is Riemann integrable there, and the Riemann integrals converge to
its integral. -/
theorem tendsto_riemannIntegral_of_tendstoUniformlyOn_Icc
    {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hF : ∀ n, RiemannIntegrableOn (F n) a b)
    (hu : TendstoUniformlyOn F f atTop (Set.Icc a b)) :
    ∃ hf : RiemannIntegrableOn f a b,
      Tendsto (fun n => riemannIntegral (F n) a b (hF n)) atTop
        (𝓝 (riemannIntegral f a b hf)) := by
  classical
  by_cases hlt : a < b
  · have herr (d : ℝ) (hd : 0 < d) :
        ∀ᶠ n in atTop, ∀ x ∈ Set.Icc a b, |F n x - f x| ≤ d := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) d hd] with n hn x hx
      exact le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using hn x hx)
    obtain ⟨n, hn⟩ := (herr 1 zero_lt_one).exists
    obtain ⟨M, hM⟩ := (hF n).1
    have hfM : ∀ x ∈ Set.Icc a b, |f x| ≤ M + 1 := by
      intro x hx
      calc
        |f x| = |F n x + (f x - F n x)| := by ring_nf
        _ ≤ |F n x| + |f x - F n x| := abs_add_le _ _
        _ ≤ M + 1 := add_le_add (hM x hx) (by simpa [abs_sub_comm] using hn x hx)
    have hf : RiemannIntegrableOn f a b := by
      apply riemannIntegrable_of_upper_lower_gap ⟨_, hfM⟩
      intro ε hε
      let d := ε / (4 * (b - a))
      have hd : 0 < d := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hlt))
      have hδ : d * (b - a) = ε / 4 := by
        dsimp [d]
        field_simp [sub_ne_zero.mpr hlt.ne']
      obtain ⟨k, hk⟩ := (herr d hd).exists
      obtain ⟨B, hB⟩ := (hF k).1
      obtain ⟨P, hP⟩ := exists_small_darboux_gap hab (hF k) (half_pos hε)
      have h1 := upperDarbouxSum_le_add_of_le (f := f) (d := d) P hB fun x hx =>
        by linarith [(abs_le.mp (hk x hx)).1]
      have h2 := lowerDarbouxSum_le_add_of_le (g := f) (d := d) P hB fun x hx =>
        by linarith [(abs_le.mp (hk x hx)).2]
      exact ⟨P, by linarith⟩
    refine ⟨hf, Metric.tendsto_nhds.2 ?_⟩
    intro ε hε
    let d := ε / (2 * (b - a))
    have hd : 0 < d := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hlt))
    have hδ : d * (b - a) = ε / 2 := by
      dsimp [d]
      field_simp [sub_ne_zero.mpr hlt.ne']
    filter_upwards [herr d hd] with k hk
    obtain ⟨B, hB⟩ := (hF k).1
    obtain ⟨P₀⟩ := intervalPartition_nonempty hab
    have bound {u v : ℝ → ℝ} {A C : ℝ}
        (hA : ∀ x ∈ Set.Icc a b, |u x| ≤ A) (hC : ∀ x ∈ Set.Icc a b, |v x| ≤ C)
        (h : ∀ x ∈ Set.Icc a b, u x ≤ v x + d) :
        lowerDarbouxIntegral u a b ≤ lowerDarbouxIntegral v a b + d * (b - a) := by
      rw [lowerDarbouxIntegral_eq_sSup]
      apply csSup_le (s := Set.range fun P : IntervalPartition a b => lowerDarbouxSum u P)
        ⟨_, ⟨P₀, rfl⟩⟩
      rintro _ ⟨P, rfl⟩
      refine (lowerDarbouxSum_le_add_of_le P hA h).trans (add_le_add ?_ le_rfl)
      rw [lowerDarbouxIntegral_eq_sSup]
      exact le_csSup (darbouxSum_ranges hC).1 ⟨P, rfl⟩
    have h1 := bound hB hfM fun x hx => by linarith [(abs_le.mp (hk x hx)).2]
    have h2 := bound hfM hB fun x hx => by linarith [(abs_le.mp (hk x hx)).1]
    rw [Real.dist_eq, riemannIntegral_eq_lowerDarbouxIntegral, riemannIntegral_eq_lowerDarbouxIntegral]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · obtain rfl := le_antisymm hab (le_of_not_gt hlt)
    have hf : RiemannIntegrableOn f a a := by
      apply ContinuousOn.riemannIntegrableOn
      rw [Set.Icc_self]
      exact continuousOn_singleton f a
    have zero (g : ℝ → ℝ) (hg : RiemannIntegrableOn g a a) :
        riemannIntegral g a a hg = 0 := by
      have hin := riemannIntegral_bounds le_rfl hg (m := g a) (M := g a)
        (by simp [Set.Icc_self]) (by simp [Set.Icc_self])
      exact le_antisymm (by simpa using hin.2) (by simpa using hin.1)
    exact ⟨hf, by simp only [zero]; exact tendsto_const_nhds⟩

end ReasLib

end

end
