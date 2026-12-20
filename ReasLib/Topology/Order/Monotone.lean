/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Order.Interval
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monotone functions and limits

For monotone and antitone real functions, one-sided limits and limits at
infinity are expressed as suprema or infima of the relevant images when
bounded, and as infinite limits in the corresponding unbounded cases.
For a nonconstant monotone function on an interval, continuity is
equivalent to having an interval as its range. The inverse of a strictly
increasing function on an interval is continuous on its range.

The file also gives an infimum limit for decreasing sequences and
relates monotonicity to antitonicity under negation of extended-real functions.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 3, Section 6.
-/

public section

open Filter

namespace Real

/-- A monotone real function on a subset has left limit equal to the supremum of its bounded left-slice image. -/
lemma monotoneOn_left_limit_sup {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddAbove (f '' (S ∩ Set.Iio c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sSup (f '' (S ∩ Set.Iio c)))) := by
  classical
  have hne : (S ∩ Set.Iio c).Nonempty := by
    rcases Set.eq_empty_or_nonempty (S ∩ Set.Iio c) with h | h
    · have : False := by
        simp [h] at hc
      exact this.elim
    · exact h
  refine tendsto_order.2 ?_
  constructor
  · intro b hb
    have h_exists : ∃ x ∈ S ∩ Set.Iio c, b < f x := by
      classical
      by_contra h
      have hcontra : ∀ x, x ∈ S ∩ Set.Iio c → f x ≤ b := by
        classical
        have h' := h
        push Not at h'
        intro x hx
        exact h' x hx
      have hSup_le : sSup (f '' (S ∩ Set.Iio c)) ≤ b := by
        refine csSup_le (hne.image _) ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hcontra x hx
      exact (not_lt_of_ge hSup_le hb).elim
    rcases h_exists with ⟨x0, hx0, hbfx0⟩
    have hx0lt : x0 < c := hx0.2
    have hδpos : 0 < (c - x0) / 2 := by linarith
    have hsubset :
        Metric.ball c ((c - x0) / 2) ∩ (S ∩ Set.Iio c) ⊆ {x | b < f x} := by
      intro x hx
      have hxball : dist x c < (c - x0) / 2 := by
        simpa [Metric.ball] using hx.1
      have hdist : |x - c| < (c - x0) / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hxball
      have hcx : c - x < (c - x0) / 2 := by
        linarith [(abs_lt.mp hdist).1]
      have hxgt : x0 < x := by linarith
      have hmono : f x0 ≤ f x := hf hx0.1 hx.2.1 (le_of_lt hxgt)
      exact lt_of_lt_of_le hbfx0 hmono
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Metric.ball c ((c - x0) / 2), Metric.ball_mem_nhds _ hδpos,
            S ∩ Set.Iio c, by simp, ?_⟩
    intro x hx
    exact hsubset hx
  · intro b hb
    have hsubset : S ∩ Set.Iio c ⊆ {x | f x < b} := by
      intro x hx
      have hxle : f x ≤ sSup (f '' (S ∩ Set.Iio c)) :=
        le_csSup hB ⟨x, hx, rfl⟩
      exact lt_of_le_of_lt hxle hb
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Set.univ, Filter.univ_mem, S ∩ Set.Iio c, by simp, ?_⟩
    intro x hx
    exact hsubset hx.2

/-- A monotone real function tends to positive infinity from the left when its left-slice image is unbounded above. -/
lemma monotoneOn_left_limit_atTop {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddAbove (f '' (S ∩ Set.Iio c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop := by
  classical
  have hne : (S ∩ Set.Iio c).Nonempty := by
    rcases Set.eq_empty_or_nonempty (S ∩ Set.Iio c) with h | h
    · have : False := by
        simp [h] at hc
      exact this.elim
    · exact h
  refine tendsto_atTop.2 ?_
  intro M
  rcases not_bddAbove_iff.1 hUnb M with ⟨y, hy, hMy⟩
  rcases hy with ⟨x0, hx0, rfl⟩
  have hx0lt : x0 < c := hx0.2
  have hδpos : 0 < (c - x0) / 2 := by linarith
  have hsubset :
      Metric.ball c ((c - x0) / 2) ∩ (S ∩ Set.Iio c) ⊆ {x | M ≤ f x} := by
    intro x hx
    have hxball : dist x c < (c - x0) / 2 := by
      simpa [Metric.ball] using hx.1
    have hdist : |x - c| < (c - x0) / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hxball
    have hcx : c - x < (c - x0) / 2 := by
      linarith [(abs_lt.mp hdist).1]
    have hxgt : x0 < x := by linarith
    have hmono : f x0 ≤ f x := hf hx0.1 hx.2.1 (le_of_lt hxgt)
    exact le_trans (le_of_lt hMy) hmono
  refine mem_inf_iff_superset.2 ?_
  refine ⟨Metric.ball c ((c - x0) / 2), Metric.ball_mem_nhds _ hδpos,
          S ∩ Set.Iio c, by simp, ?_⟩
  intro x hx
  exact hsubset hx

/-- A monotone real function on a subset has right limit equal to the infimum of its bounded right-slice image. -/
lemma monotoneOn_right_limit_inf {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddBelow (f '' (S ∩ Set.Ioi c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sInf (f '' (S ∩ Set.Ioi c)))) := by
  classical
  have hne : (S ∩ Set.Ioi c).Nonempty := by
    rcases Set.eq_empty_or_nonempty (S ∩ Set.Ioi c) with h | h
    · have : False := by
        simp [h] at hc
      exact this.elim
    · exact h
  refine tendsto_order.2 ?_
  constructor
  · intro b hb
    have hsubset : S ∩ Set.Ioi c ⊆ {x | b < f x} := by
      intro x hx
      have hle : sInf (f '' (S ∩ Set.Ioi c)) ≤ f x :=
        csInf_le hB ⟨x, hx, rfl⟩
      exact lt_of_lt_of_le hb hle
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Set.univ, Filter.univ_mem, S ∩ Set.Ioi c, by simp, ?_⟩
    intro x hx
    exact hsubset hx.2
  · intro b hb
    have h_exists : ∃ x ∈ S ∩ Set.Ioi c, f x < b := by
      classical
      by_contra h
      have hcontra : ∀ x, x ∈ S ∩ Set.Ioi c → b ≤ f x := by
        classical
        have h' := h
        push Not at h'
        intro x hx
        exact h' x hx
      have hInf_ge : b ≤ sInf (f '' (S ∩ Set.Ioi c)) := by
        refine le_csInf (hne.image _) ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hcontra x hx
      exact (not_lt_of_ge hInf_ge hb).elim
    rcases h_exists with ⟨x0, hx0, hfx0lt⟩
    have hx0gt : c < x0 := hx0.2
    have hδpos : 0 < (x0 - c) / 2 := by linarith
    have hsubset :
        Metric.ball c ((x0 - c) / 2) ∩ (S ∩ Set.Ioi c) ⊆ {x | f x < b} := by
      intro x hx
      have hxball : dist x c < (x0 - c) / 2 := by
        simpa [Metric.ball] using hx.1
      have hdist : |x - c| < (x0 - c) / 2 := by
        simpa [Real.dist_eq] using hxball
      have hxlt : x - c < (x0 - c) / 2 := (abs_lt.mp hdist).2
      have hxc : x < x0 := by linarith
      have hmono : f x ≤ f x0 := hf hx.2.1 hx0.1 (le_of_lt hxc)
      exact lt_of_le_of_lt hmono hfx0lt
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Metric.ball c ((x0 - c) / 2), Metric.ball_mem_nhds _ hδpos,
            S ∩ Set.Ioi c, by simp, ?_⟩
    intro x hx
    exact hsubset hx

/-- A monotone real function tends to negative infinity from the right when its right-slice image is unbounded below. -/
lemma monotoneOn_right_limit_atBot {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddBelow (f '' (S ∩ Set.Ioi c))) :
    Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot := by
  classical
  have hne : (S ∩ Set.Ioi c).Nonempty := by
    rcases Set.eq_empty_or_nonempty (S ∩ Set.Ioi c) with h | h
    · have : False := by
        simp [h] at hc
      exact this.elim
    · exact h
  refine tendsto_atBot.2 ?_
  intro M
  rcases not_bddBelow_iff.1 hUnb M with ⟨y, hy, hyM⟩
  rcases hy with ⟨x0, hx0, rfl⟩
  have hx0gt : c < x0 := hx0.2
  have hδpos : 0 < (x0 - c) / 2 := by linarith
  have hsubset :
      Metric.ball c ((x0 - c) / 2) ∩ (S ∩ Set.Ioi c) ⊆ {x | f x ≤ M} := by
    intro x hx
    have hxball : dist x c < (x0 - c) / 2 := by
      simpa [Metric.ball] using hx.1
    have hdist : |x - c| < (x0 - c) / 2 := by
      simpa [Real.dist_eq] using hxball
    have hxlt : x - c < (x0 - c) / 2 := (abs_lt.mp hdist).2
    have hxc : x < x0 := by linarith
    have hmono : f x ≤ f x0 := hf hx.2.1 hx0.1 (le_of_lt hxc)
    exact le_trans hmono (le_of_lt hyM)
  refine mem_inf_iff_superset.2 ?_
  refine ⟨Metric.ball c ((x0 - c) / 2), Metric.ball_mem_nhds _ hδpos,
          S ∩ Set.Ioi c, by simp, ?_⟩
  intro x hx
  exact hsubset hx

/-- At positive infinity within a subset, a monotone real function tends to its image supremum or to positive infinity according to boundedness. -/
lemma monotoneOn_limit_atTop_cases {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)) :
    (BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (f '' S)))) ∧
    (¬ BddAbove (f '' S) →
        Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop) := by
  classical
  have hneS : S.Nonempty := by
    rcases Set.eq_empty_or_nonempty S with h | h
    · have : ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) = ⊥ := by
        simp [h]
      exact (hS.ne this).elim
    · exact h
  constructor
  · intro hB
    refine tendsto_order.2 ?_
    constructor
    · intro b hb
      have h_exists : ∃ x ∈ S, b < f x := by
        classical
        by_contra h
        have hcontra : ∀ x, x ∈ S → f x ≤ b := by
          classical
          have h' := h
          push Not at h'
          intro x hx
          exact h' x hx
        have hSup_le : sSup (f '' S) ≤ b := by
          refine csSup_le ?_ ?_
          · exact hneS.image _
          · intro y hy
            rcases hy with ⟨x, hx, rfl⟩
            exact hcontra x hx
        exact (not_lt_of_ge hSup_le hb).elim
      rcases h_exists with ⟨x0, hx0, hfx0⟩
      have hsubset :
          Set.Ici x0 ∩ S ⊆ {x | b < f x} := by
        intro x hx
        have hmono : f x0 ≤ f x := hf hx0 hx.2 hx.1
        exact lt_of_lt_of_le hfx0 hmono
      refine mem_inf_iff_superset.2 ?_
      refine ⟨Set.Ici x0, ?_, S, by simp, ?_⟩
      · exact (mem_atTop_sets).2 ⟨x0, by intro x hx; exact hx⟩
      · intro x hx
        exact hsubset hx
    · intro b hb
      have hsubset : S ⊆ {x | f x < b} := by
        intro x hx
        have hxle : f x ≤ sSup (f '' S) := le_csSup hB ⟨x, hx, rfl⟩
        exact lt_of_le_of_lt hxle hb
      refine mem_inf_iff_superset.2 ?_
      refine ⟨Set.univ, Filter.univ_mem, S, by simp, ?_⟩
      intro x hx
      exact hsubset hx.2
  · intro hUnb
    refine tendsto_atTop.2 ?_
    intro M
    rcases not_bddAbove_iff.1 hUnb M with ⟨y, hy, hyM⟩
    rcases hy with ⟨x0, hx0, rfl⟩
    have hsubset : Set.Ici x0 ∩ S ⊆ {x | M ≤ f x} := by
      intro x hx
      have hmono : f x0 ≤ f x := hf hx0 hx.2 hx.1
      exact le_trans (le_of_lt hyM) hmono
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Set.Ici x0, ?_, S, by simp, ?_⟩
    · exact (mem_atTop_sets).2 ⟨x0, by intro x hx; exact hx⟩
    · intro x hx
      exact hsubset hx

/-- At negative infinity within a subset, a monotone real function tends to its image infimum or to negative infinity according to boundedness. -/
lemma monotoneOn_limit_atBot_cases {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)) :
    (BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (f '' S)))) ∧
    (¬ BddBelow (f '' S) →
        Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot) := by
  classical
  have hneS : S.Nonempty := by
    rcases Set.eq_empty_or_nonempty S with h | h
    · have : ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) = ⊥ := by
        simp [h]
      exact (hS.ne this).elim
    · exact h
  constructor
  · intro hB
    refine tendsto_order.2 ?_
    constructor
    · intro b hb
      have hsubset : S ⊆ {x | b < f x} := by
        intro x hx
        have hle : sInf (f '' S) ≤ f x := csInf_le hB ⟨x, hx, rfl⟩
        exact lt_of_lt_of_le hb hle
      refine mem_inf_iff_superset.2 ?_
      refine ⟨Set.univ, Filter.univ_mem, S, by simp, ?_⟩
      intro x hx
      exact hsubset hx.2
    · intro b hb
      have h_exists : ∃ x ∈ S, f x < b := by
        classical
        by_contra h
        have hcontra : ∀ x, x ∈ S → b ≤ f x := by
          classical
          have h' := h
          push Not at h'
          intro x hx
          exact h' x hx
        have hInf_ge : b ≤ sInf (f '' S) := by
          refine le_csInf (hneS.image _) ?_
          intro y hy
          rcases hy with ⟨x, hx, rfl⟩
          exact hcontra x hx
        exact (not_lt_of_ge hInf_ge hb).elim
      rcases h_exists with ⟨x0, hx0, hfx0lt⟩
      have hsubset :
          Set.Iic x0 ∩ S ⊆ {x | f x < b} := by
        intro x hx
        have hmono : f x ≤ f x0 := hf hx.2 hx0 hx.1
        exact lt_of_le_of_lt hmono hfx0lt
      refine mem_inf_iff_superset.2 ?_
      refine ⟨Set.Iic x0, ?_, S, by simp, ?_⟩
      · exact (mem_atBot_sets).2 ⟨x0, by intro x hx; exact hx⟩
      · intro x hx
        exact hsubset hx
  · intro hUnb
    refine tendsto_atBot.2 ?_
    intro M
    rcases not_bddBelow_iff.1 hUnb M with ⟨y, hy, hyM⟩
    rcases hy with ⟨x0, hx0, rfl⟩
    have hsubset : Set.Iic x0 ∩ S ⊆ {x | f x ≤ M} := by
      intro x hx
      have hmono : f x ≤ f x0 := hf hx.2 hx0 hx.1
      exact le_trans hmono (le_of_lt hyM)
    refine mem_inf_iff_superset.2 ?_
    refine ⟨Set.Iic x0, ?_, S, by simp, ?_⟩
    · exact (mem_atBot_sets).2 ⟨x0, by intro x hx; exact hx⟩
    · intro x hx
      exact hsubset hx

/-- An antitone real function on a subset has left limit equal to the infimum of its bounded left-slice image. -/
lemma antitoneOn_left_limit_inf {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hB : BddBelow (g '' (S ∩ Set.Iio c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
      (nhds (sInf (g '' (S ∩ Set.Iio c)))) := by
  have hmono : MonotoneOn (-g) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  rcases hB with ⟨m, hm⟩
  have hB' : BddAbove ((-g) '' (S ∩ Set.Iio c)) := by
    refine ⟨-m, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have : m ≤ g x := hm ⟨x, hx, rfl⟩
    simpa using (neg_le_neg this)
  have hlim := monotoneOn_left_limit_sup hmono hc hB'
  have hneg_fun :
      Tendsto (fun x => g x) (nhdsWithin c (S ∩ Set.Iio c))
        (nhds (- sSup ((-g) '' (S ∩ Set.Iio c)))) := by
    simpa [Function.comp, Pi.neg_apply, neg_neg] using (hlim.neg)
  have hneg :
      Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
        (nhds (- sSup ((-g) '' (S ∩ Set.Iio c)))) := by
    simpa using hneg_fun
  have himage :
      - (g '' (S ∩ Set.Iio c)) = (-g) '' (S ∩ Set.Iio c) := by
    simpa [Function.comp] using
      (Set.image_image (fun x => -x) g (S ∩ Set.Iio c))
  have hneg_set :
      Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
        (nhds (- sSup (- (g '' (S ∩ Set.Iio c))))) := by
    simpa [himage] using hneg
  simpa only [Real.sInf_def] using hneg_set

/-- An antitone real function tends to negative infinity from the left when its left-slice image is unbounded below. -/
lemma antitoneOn_left_limit_atBot {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Iio c))
    (hUnb : ¬ BddBelow (g '' (S ∩ Set.Iio c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot := by
  have hmono : MonotoneOn (-g) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  have hUnb' : ¬ BddAbove ((-g) '' (S ∩ Set.Iio c)) := by
    intro h
    rcases h with ⟨M, hM⟩
    apply hUnb
    refine ⟨-M, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxM : (-g x) ≤ M := hM ⟨x, hx, rfl⟩
    have : -M ≤ g x := by linarith
    exact this
  have hlim := monotoneOn_left_limit_atTop hmono hc hUnb'
  exact (tendsto_neg_atTop_iff).1 hlim

/-- An antitone real function on a subset has right limit equal to the supremum of its bounded right-slice image. -/
lemma antitoneOn_right_limit_sup {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hB : BddAbove (g '' (S ∩ Set.Ioi c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
      (nhds (sSup (g '' (S ∩ Set.Ioi c)))) := by
  have hmono : MonotoneOn (-g) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  rcases hB with ⟨M, hM⟩
  have hB' : BddBelow ((-g) '' (S ∩ Set.Ioi c)) := by
    refine ⟨-M, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hxM : g x ≤ M := hM ⟨x, hx, rfl⟩
    exact neg_le_neg hxM
  have hlim := monotoneOn_right_limit_inf hmono hc hB'
  have hneg_fun :
      Tendsto (fun x => g x) (nhdsWithin c (S ∩ Set.Ioi c))
        (nhds (- sInf ((-g) '' (S ∩ Set.Ioi c)))) := by
    simpa [Function.comp, Pi.neg_apply, neg_neg] using (hlim.neg)
  have hneg :
      Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
        (nhds (- sInf ((-g) '' (S ∩ Set.Ioi c)))) := by
    simpa using hneg_fun
  have himage :
      - (g '' (S ∩ Set.Ioi c)) = (-g) '' (S ∩ Set.Ioi c) := by
    simpa [Function.comp] using
      (Set.image_image (fun x => -x) g (S ∩ Set.Ioi c))
  have hneg_set :
      Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
        (nhds (- sInf (- (g '' (S ∩ Set.Ioi c))))) := by
    simpa [himage] using hneg
  simpa [Real.sInf_def] using hneg_set

/-- An antitone real function tends to positive infinity from the right when its right-slice image is unbounded above. -/
lemma antitoneOn_right_limit_atTop {S : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : AntitoneOn g S) (hc : c ∈ closure (S ∩ Set.Ioi c))
    (hUnb : ¬ BddAbove (g '' (S ∩ Set.Ioi c))) :
    Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop := by
  have hmono : MonotoneOn (fun x => -g x) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  have hUnb' : ¬ BddBelow ((fun x => -g x) '' (S ∩ Set.Ioi c)) := by
    intro h
    rcases h with ⟨M, hM⟩
    apply hUnb
    refine ⟨-M, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hbound : M ≤ -g x := hM ⟨x, hx, rfl⟩
    have : g x ≤ -M := by linarith
    exact this
  have hlim := monotoneOn_right_limit_atBot hmono hc hUnb'
  exact (tendsto_neg_atBot_iff).1 hlim

/-- At positive infinity within a subset, an antitone real function tends to its image infimum or to negative infinity according to boundedness. -/
lemma antitoneOn_limit_atTop_cases {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)) :
    (BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sInf (g '' S)))) ∧
    (¬ BddBelow (g '' S) →
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot) := by
  have hmono : MonotoneOn (fun x => -g x) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  have hcases := monotoneOn_limit_atTop_cases hmono hS
  constructor
  · intro hB
    rcases hB with ⟨m, hm⟩
    have hB' : BddAbove ((-g) '' S) := by
      refine ⟨-m, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      have hx : m ≤ g x := hm ⟨x, hx, rfl⟩
      have : (-g x) ≤ -m := by linarith
      exact this
    have hlim := hcases.1 hB'
    have hneg_fun :
        Tendsto (fun x => g x) ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sSup ((-g) '' S))) := by
      simpa [Function.comp, Pi.neg_apply, neg_neg] using (hlim.neg)
    have hneg :
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sSup ((-g) '' S))) := by
      simpa using hneg_fun
    have himage : - (g '' S) = (-g) '' S := by
      simpa [Function.comp] using (Set.image_image (fun x => -x) g S)
    have hneg_set :
        Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sSup (- (g '' S)))) := by
      simpa [himage] using hneg
    simpa only [Real.sInf_def] using hneg_set
  · intro hUnb
    have hUnb' : ¬ BddAbove ((-g) '' S) := by
      intro h
      rcases h with ⟨M, hM⟩
      apply hUnb
      refine ⟨-M, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxM : (-g x) ≤ M := hM ⟨x, hx, rfl⟩
      have : -M ≤ g x := by linarith
      exact this
    have hlim := hcases.2 hUnb'
    exact (tendsto_neg_atTop_iff).1 hlim

/-- At negative infinity within a subset, an antitone real function tends to its image supremum or to positive infinity according to boundedness. -/
lemma antitoneOn_limit_atBot_cases {S : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g S)
    (hS : Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)) :
    (BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (sSup (g '' S)))) ∧
    (¬ BddAbove (g '' S) →
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop) := by
  have hmono : MonotoneOn (-g) S := by
    intro x hx y hy hxy
    exact neg_le_neg (hg hx hy hxy)
  have hcases := monotoneOn_limit_atBot_cases hmono hS
  constructor
  · intro hB
    rcases hB with ⟨m, hm⟩
    have hB' : BddBelow ((-g) '' S) := by
      refine ⟨-m, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      have hx : g x ≤ m := hm ⟨x, hx, rfl⟩
      have : -m ≤ -g x := by linarith
      exact this
    have hlim := hcases.1 hB'
    have hneg_fun :
        Tendsto (fun x => g x) ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sInf ((-g) '' S))) := by
      simpa [Function.comp, Pi.neg_apply, neg_neg] using (hlim.neg)
    have hneg :
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sInf ((-g) '' S))) := by
      simpa using hneg_fun
    have himage : - (g '' S) = (-g) '' S := by
      simpa [Function.comp] using (Set.image_image (fun x => -x) g S)
    have hneg_set :
        Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
          (nhds (- sInf (- (g '' S)))) := by
      simpa [himage] using hneg
    simpa [Real.sInf_def] using hneg_set
  · intro hUnb
    have hUnb' : ¬ BddBelow ((-g) '' S) := by
      intro h
      rcases h with ⟨M, hM⟩
      apply hUnb
      refine ⟨-M, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxM : M ≤ -g x := hM ⟨x, hx, rfl⟩
      have : g x ≤ -M := by linarith
      exact this
    have hlim := hcases.2 hUnb'
    exact (tendsto_neg_atBot_iff).1 hlim

/-- A nonconstant monotone real function on an interval has order-connected range exactly when it is continuous. -/
theorem monotone_range_ordConnected_iff_continuous {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Monotone f) (hconst : ∃ x y : I, f x ≠ f y) :
    Set.OrdConnected (Set.range f) ↔ Continuous f := by
  classical
  constructor
  · intro hOC
    -- Argue by contrapositive: a discontinuity produces a gap in the range.
    by_contra hcont
    have hnotall : ¬ ∀ x : I, ContinuousAt f x := by
      intro h
      exact hcont (continuous_iff_continuousAt.mpr h)
    rcases not_forall.mp hnotall with ⟨c, hnc⟩
    -- Extend `f` to a monotone function on `ℝ` so that we can work with the
    -- one-sided limits on the two interval slices.
    let g : ℝ → ℝ := fun x => if hx : x ∈ I then f ⟨x, hx⟩ else f c
    have hg_mono : MonotoneOn g I := by
      intro x hx y hy hxy
      have hxy' : (⟨x, hx⟩ : I) ≤ ⟨y, hy⟩ := hxy
      have hmono := hf hxy'
      simpa [g, hx, hy] using hmono
    -- `I` contains a point different from `c`.
    have hneI : ∃ z : I, z ≠ c := by
      rcases hconst with ⟨x0, x1, hval⟩
      by_cases hxc : x0 = c
      · refine ⟨x1, ?_⟩
        intro h
        apply hval
        calc
          f x0 = f c := by simp [hxc]
          _ = f x1 := by simp [h]
      · exact ⟨x0, hxc⟩
    rcases hneI with ⟨z, hzne⟩
    have hside : (∃ x ∈ I, x < c) ∨ (∃ x ∈ I, c < x) := by
      have hzlt_or : z < c ∨ c < z := lt_or_gt_of_ne hzne
      cases hzlt_or with
      | inl hlt => exact Or.inl ⟨z, z.property, hlt⟩
      | inr hgt => exact Or.inr ⟨z, z.property, hgt⟩
    classical
    have hantic : AntitoneOn (fun x => -g x) I := by
      intro x hx y hy hxy
      exact neg_le_neg (hg_mono hx hy hxy)
    have hrange : Set.range f = g '' I := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.property, by simp [g, x.property]⟩
      · rintro ⟨x, hxI, rfl⟩
        exact ⟨⟨x, hxI⟩, by simp [g, hxI]⟩
    -- Non-continuity transfers to the extension `g` within `I`.
    have hnot_cont_within : ¬ ContinuousWithinAt g I (c : ℝ) := by
      intro hcont_within
      apply hnc
      have hcomp :
          ContinuousWithinAt (fun x : I => g x) Set.univ c :=
        hcont_within.comp
          (continuous_subtype_val.continuousWithinAt :
            ContinuousWithinAt Subtype.val Set.univ c)
          (by intro x hx; simp [x.property])
      have hcont_restrict : ContinuousAt (fun x : I => g x) c := by
        simpa [ContinuousWithinAt, nhdsWithin_univ] using! hcomp
      have hfg : (fun x : I => g x) = f := by
        funext x; simp [g, x.property]
      simpa [hfg] using hcont_restrict
    have hnot_left_or_right :
        ¬ ContinuousWithinAt g (I ∩ Set.Iio (c : ℝ)) (c : ℝ) ∨
          ¬ ContinuousWithinAt g (I ∩ Set.Ioi (c : ℝ)) (c : ℝ) := by
      have hiff :=
        (continuousWithinAt_iff_continuous_left'_right' (a := (c : ℝ))
            (f := g) (s := I))
      have hnot := mt hiff.mpr hnot_cont_within
      classical
      by_contra h
      push Not at h
      exact hnot ⟨h.1, h.2⟩
    -- Useful bounds.
    let a := sSup (g '' (I ∩ Set.Iio (c : ℝ)))
    let b := sInf (g '' (I ∩ Set.Ioi (c : ℝ)))
    have hleft_bdd : BddAbove (g '' (I ∩ Set.Iio (c : ℝ))) := by
      refine ⟨g c, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hg_mono hx.1 c.property (le_of_lt hx.2)
    have hright_bdd : BddBelow (g '' (I ∩ Set.Ioi (c : ℝ))) := by
      refine ⟨g c, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hg_mono c.property hx.1 (le_of_lt hx.2)
    have hleft_bound : ∀ {x}, x ∈ I → x < c → g x ≤ a := by
      intro x hxI hxlt
      have hxset : x ∈ I ∩ Set.Iio (c : ℝ) := ⟨hxI, hxlt⟩
      exact le_csSup hleft_bdd ⟨x, hxset, rfl⟩
    have hright_bound : ∀ {x}, x ∈ I → c < x → b ≤ g x := by
      intro x hxI hxgt
      have hxset : x ∈ I ∩ Set.Ioi (c : ℝ) := ⟨hxI, hxgt⟩
      exact csInf_le hright_bdd ⟨x, hxset, rfl⟩
    -- Split depending on the side of discontinuity.
    rcases hnot_left_or_right with hleft_fail | hright_fail
    · -- Discontinuity from the left.
      -- There must be a point strictly to the left of `c`.
      have hleft_exists : ∃ x ∈ I, x < c := by
        classical
        by_contra hnone
        have hset : I ∩ Set.Iio (c : ℝ) = ∅ := by
          ext x; constructor
          · intro hx; rcases hx with ⟨hxI, hxlt⟩; exact (hnone ⟨x, hxI, hxlt⟩).elim
          · intro hx; cases hx
        have hcont_left : ContinuousWithinAt g (I ∩ Set.Iio (c : ℝ)) (c : ℝ) := by
          simp [ContinuousWithinAt, hset, tendsto_bot]
        exact hleft_fail hcont_left
      rcases hleft_exists with ⟨x1, hx1I, hx1lt⟩
      have hclosure := Set.OrdConnected.mem_closure_inter_Iio hI ⟨x1, hx1I, hx1lt⟩
      have hleft_limit :
          Tendsto g (nhdsWithin (c : ℝ) (I ∩ Set.Iio (c : ℝ))) (nhds a) :=
        monotoneOn_left_limit_sup hg_mono hclosure hleft_bdd
      have ha_le_gc : a ≤ g c := by
        refine csSup_le ?_ ?_
        · exact ⟨g x1, ⟨x1, ⟨hx1I, hx1lt⟩, rfl⟩⟩
        · intro y hy
          rcases hy with ⟨x, hx, rfl⟩
          exact hg_mono hx.1 c.property (le_of_lt hx.2)
      have hneq : a ≠ g c := by
        intro h
        apply hleft_fail
        simpa [h, a] using! hleft_limit
      have ha_lt_gc : a < g c := lt_of_le_of_ne ha_le_gc hneq
      obtain ⟨y, hay, hyc⟩ := exists_between ha_lt_gc
      have hy_not : y ∉ Set.range f := by
        intro hy
        rcases hy with ⟨w, rfl⟩
        rcases lt_trichotomy (w : ℝ) (c : ℝ) with hxc | hxc | hxc
        · have hxI : (w : ℝ) ∈ I := w.property
          have hxy : g w ≤ a := hleft_bound hxI hxc
          have hgx : g w = (f w) := by simp [g, w.property]
          have hay' : a < g w := by simpa [hgx] using hay
          linarith
        · have hxc' : (w : ℝ) = c := hxc
          have hx_sub : w = c := Subtype.ext hxc'
          have hyc' : (f c : ℝ) < f c := by
            have hyc₁ : f w < g c := by simpa using hyc
            have hyc₂ : f c < g c := by simpa [hx_sub] using hyc₁
            have hgc : g c = f c := by simp [g, c.property]
            exact hgc ▸ hyc₂
          exact (lt_irrefl _ : ¬ (f c : ℝ) < f c) hyc'
        · have hxI : (w : ℝ) ∈ I := w.property
          have hmono : g c ≤ g w := hg_mono c.property hxI (le_of_lt hxc)
          have hgx : g w = (f w) := by simp [g, w.property]
          have hyc' : g w < g c := by
            have hyc' : f w < g c := by simpa using hyc
            simpa [hgx] using hyc'
          exact (not_lt_of_ge hmono) hyc'
      have hx1range : g x1 ∈ g '' I := ⟨x1, hx1I, rfl⟩
      have hcrange : g c ∈ g '' I := ⟨c, c.property, rfl⟩
      have hyIcc : y ∈ Set.Icc (g x1) (g c) := by
        refine ⟨?_, ?_⟩
        · have hx1le : g x1 ≤ a := hleft_bound hx1I hx1lt
          linarith
        · linarith
      have hy_range : y ∈ Set.range f :=
        hOC.out (by simpa [hrange] using hx1range) (by simpa [hrange] using hcrange)
          hyIcc
      exact hy_not hy_range
    · -- Discontinuity from the right.
      have hright_exists : ∃ x ∈ I, c < x := by
        classical
        by_contra hnone
        have hset : I ∩ Set.Ioi (c : ℝ) = ∅ := by
          ext x; constructor
          · intro hx; rcases hx with ⟨hxI, hxgt⟩; exact (hnone ⟨x, hxI, hxgt⟩).elim
          · intro hx; cases hx
        have hcont_right : ContinuousWithinAt g (I ∩ Set.Ioi (c : ℝ)) (c : ℝ) := by
          simp [ContinuousWithinAt, hset, tendsto_bot]
        exact hright_fail hcont_right
      rcases hright_exists with ⟨x2, hx2I, hcx2⟩
      have hclosure := Set.OrdConnected.mem_closure_inter_Ioi hI ⟨x2, hx2I, hcx2⟩
      have hright_limit :
          Tendsto g (nhdsWithin (c : ℝ) (I ∩ Set.Ioi (c : ℝ))) (nhds b) :=
        monotoneOn_right_limit_inf hg_mono hclosure hright_bdd
      have hgc_le_b : g c ≤ b := by
        refine le_csInf ?_ ?_
        · exact ⟨g x2, ⟨x2, ⟨hx2I, hcx2⟩, rfl⟩⟩
        · intro y hy
          rcases hy with ⟨x, hx, rfl⟩
          exact hg_mono c.property hx.1 (le_of_lt hx.2)
      have hneq : b ≠ g c := by
        intro h
        apply hright_fail
        simpa [h, b] using! hright_limit
      have gc_lt_b : g c < b := lt_of_le_of_ne hgc_le_b hneq.symm
      obtain ⟨y, hyc, hyb⟩ := exists_between gc_lt_b
      have hy_not : y ∉ Set.range f := by
        intro hy
        rcases hy with ⟨w, rfl⟩
        rcases lt_trichotomy (w : ℝ) (c : ℝ) with hxc | hxc | hxc
        · have hxI : (w : ℝ) ∈ I := w.property
          have hmono : g w ≤ g c := hg_mono hxI c.property (le_of_lt hxc)
          have hgx : g w = (f w) := by simp [g, hxI]
          have hyc' : g c < g w := by
            have hyc'' : g c < f w := by simpa using hyc
            simpa [hgx] using hyc''
          exact (not_lt_of_ge hmono) hyc'
        · have hxc' : (w : ℝ) = c := hxc
          have hx_sub : w = c := Subtype.ext hxc'
          have hyc' : (f c : ℝ) < f c := by
            have hyc₁ : g c < f w := by simpa using hyc
            have hyc₂ : g c < f c := by simpa [hx_sub] using hyc₁
            have hgc : g c = f c := by simp [g, c.property]
            exact hgc ▸ hyc₂
          exact (lt_irrefl _ : ¬ (f c : ℝ) < f c) hyc'
        · have hxI : (w : ℝ) ∈ I := w.property
          have hxgt : c < w := hxc
          have hxbound : b ≤ g w := hright_bound hxI hxgt
          have hgx : g w = (f w) := by simp [g, hxI]
          have hyb' : g w < b := by
            have hyb'' : f w < b := by simpa using hyb
            simpa [hgx] using hyb''
          exact (not_lt_of_ge hxbound) hyb'
      have hcrange : g c ∈ g '' I := ⟨c, c.property, rfl⟩
      have hx2range : g x2 ∈ g '' I := ⟨x2, hx2I, rfl⟩
      have hyIcc : y ∈ Set.Icc (g c) (g x2) := by
        refine ⟨?_, ?_⟩
        · linarith
        · have hxb : b ≤ g x2 := hright_bound hx2I hcx2
          linarith
      have hy_range : y ∈ Set.range f :=
        hOC.out (by simpa [hrange] using hcrange) (by simpa [hrange] using hx2range)
          hyIcc
      exact hy_not hy_range
  · intro hcont
    refine Set.OrdConnected.mk ?_
    intro a ha b hb y hy
    rcases ha with ⟨x1, rfl⟩
    rcases hb with ⟨x2, rfl⟩
    rcases le_total x1 x2 with hle | hle
    · have hsubset : Set.Icc (x1 : ℝ) (x2 : ℝ) ⊆ I :=
        hI.out x1.property x2.property
      classical
      let g : ℝ → ℝ := fun t => if ht : t ∈ I then f ⟨t, ht⟩ else f x1
      have hcont_incl :
          Continuous fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) =>
            (⟨(t : ℝ), hsubset t.property⟩ : I) :=
        (continuous_subtype_val :
            Continuous fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) => (t : ℝ)).subtype_mk
          (by intro t; exact hsubset t.property)
      have hcont_sub : Continuous fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) => g t := by
        have hfun_eq :
            (fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) => g t) =
              (fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) =>
                f ⟨(t : ℝ), hsubset t.property⟩) := by
          funext t
          have htI : (t : ℝ) ∈ I := hsubset t.property
          simp [g, htI]
        have hcomp :
            Continuous fun t : Set.Icc (x1 : ℝ) (x2 : ℝ) =>
              f ⟨(t : ℝ), hsubset t.property⟩ :=
          hcont.comp hcont_incl
        simpa [hfun_eq] using hcomp
      have hcont_on : ContinuousOn g (Set.Icc (x1 : ℝ) (x2 : ℝ)) :=
        (continuousOn_iff_continuous_domRestrict).2 hcont_sub
      have hIVT := intermediate_value_Icc (a := (x1 : ℝ)) (b := (x2 : ℝ))
        hle hcont_on
      have hy' : y ∈ Set.Icc (g (x1 : ℝ)) (g (x2 : ℝ)) := by
        simpa [g, x1.property, x2.property] using hy
      have hgy : y ∈ g '' Set.Icc (x1 : ℝ) (x2 : ℝ) := hIVT hy'
      rcases hgy with ⟨t, htmem, hgt⟩
      have htI : t ∈ I := hsubset htmem
      refine ⟨⟨t, htI⟩, ?_⟩
      have : g t = f ⟨t, htI⟩ := by simp [g, htI]
      simpa [this] using hgt
    · have hfx : f x2 ≤ f x1 := hf hle
      have hy_le : y ≤ f x1 := le_trans hy.2 hfx
      have hy_eq : y = f x1 := le_antisymm hy_le hy.1
      refine ⟨x1, by simp [hy_eq]⟩

/-- The inverse of a strictly increasing real function on an interval is continuous on its range with the subspace topology. -/
theorem continuous_inverse_of_strictMono {I : Set ℝ} (hI : I.OrdConnected) {f : I → ℝ}
    (hf : StrictMono f) : Continuous ((StrictMono.orderIso f hf).symm) := by
  apply (@OrderTopology.continuous_iff I (Set.range f) _ _
    (@orderTopology_of_ordConnected ℝ _ _ _ I hI) _ ((StrictMono.orderIso f hf).symm)).2
  intro a
  constructor
  · have heq : (StrictMono.orderIso f hf).symm ⁻¹' Set.Ioi a =
        (Subtype.val : Set.range f → ℝ) ⁻¹' Set.Ioi (f a) := by
      ext y
      change a < (StrictMono.orderIso f hf).symm y ↔ f a < (y : ℝ)
      simpa using! ((StrictMono.orderIso f hf).lt_iff_lt
        (x := a) (y := (StrictMono.orderIso f hf).symm y)).symm
    rw [heq]
    exact isOpen_Ioi.preimage continuous_subtype_val
  · have heq : (StrictMono.orderIso f hf).symm ⁻¹' Set.Iio a =
        (Subtype.val : Set.range f → ℝ) ⁻¹' Set.Iio (f a) := by
      ext y
      change (StrictMono.orderIso f hf).symm y < a ↔ (y : ℝ) < f a
      simpa using! ((StrictMono.orderIso f hf).lt_iff_lt
        (x := (StrictMono.orderIso f hf).symm y) (y := a)).symm
    rw [heq]
    exact isOpen_Iio.preimage continuous_subtype_val

/-- For monotone and antitone real functions, one-sided and endpoint limits are given by the corresponding suprema, infima, or infinities under the stated closure and boundedness hypotheses. -/
lemma monotone_antitone_limit_cases {S : Set ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f S) (hg : AntitoneOn g S) :
    (c ∈ closure (S ∩ Set.Iio c) →
        (BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sSup (f '' (S ∩ Set.Iio c))))) ∧
        (¬ BddAbove (f '' (S ∩ Set.Iio c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Iio c)) atTop) ∧
        (BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c))
              (nhds (sInf (g '' (S ∩ Set.Iio c))))) ∧
        (¬ BddBelow (g '' (S ∩ Set.Iio c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Iio c)) atBot)) ∧
    (c ∈ closure (S ∩ Set.Ioi c) →
        (BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sInf (f '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddBelow (f '' (S ∩ Set.Ioi c)) →
            Tendsto f (nhdsWithin c (S ∩ Set.Ioi c)) atBot) ∧
        (BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c))
              (nhds (sSup (g '' (S ∩ Set.Ioi c))))) ∧
        (¬ BddAbove (g '' (S ∩ Set.Ioi c)) →
            Tendsto g (nhdsWithin c (S ∩ Set.Ioi c)) atTop)) ∧
    (Filter.NeBot ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) →
        (BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (f '' S)))) ∧
        (¬ BddAbove (f '' S) →
            Tendsto f ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atTop) ∧
        (BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (g '' S)))) ∧
        (¬ BddBelow (g '' S) →
            Tendsto g ((Filter.atTop : Filter ℝ) ⊓ Filter.principal S) atBot)) ∧
    (Filter.NeBot ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) →
        (BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sInf (f '' S)))) ∧
        (¬ BddBelow (f '' S) →
            Tendsto f ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atBot) ∧
        (BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S)
              (nhds (sSup (g '' S)))) ∧
        (¬ BddAbove (g '' S) →
            Tendsto g ((Filter.atBot : Filter ℝ) ⊓ Filter.principal S) atTop)) := by
  constructor
  · intro hc
    constructor
    · intro hB
      exact monotoneOn_left_limit_sup hf hc hB
    · constructor
      · intro hUnb
        exact monotoneOn_left_limit_atTop hf hc hUnb
      · constructor
        · intro hBg
          exact antitoneOn_left_limit_inf hg hc hBg
        · intro hUnb
          exact antitoneOn_left_limit_atBot hg hc hUnb
  · constructor
    · intro hc
      constructor
      · intro hB
        exact monotoneOn_right_limit_inf hf hc hB
      · constructor
        · intro hUnb
          exact monotoneOn_right_limit_atBot hf hc hUnb
        · constructor
          · intro hBg
            exact antitoneOn_right_limit_sup hg hc hBg
          · intro hUnb
            exact antitoneOn_right_limit_atTop hg hc hUnb
    · constructor
      · intro hS
        have hcases := monotoneOn_limit_atTop_cases hf hS
        have hcases_g := antitoneOn_limit_atTop_cases hg hS
        constructor
        · intro hB
          exact hcases.1 hB
        · constructor
          · intro hUnb
            exact hcases.2 hUnb
          · constructor
            · intro hBg
              exact hcases_g.1 hBg
            · intro hUnb
              exact hcases_g.2 hUnb
      · intro hS
        have hcases := monotoneOn_limit_atBot_cases hf hS
        have hcases_g := antitoneOn_limit_atBot_cases hg hS
        constructor
        · intro hB
          exact hcases.1 hB
        · constructor
          · intro hUnb
            exact hcases.2 hUnb
          · constructor
            · intro hBg
              exact hcases_g.1 hBg
            · intro hUnb
              exact hcases_g.2 hUnb



end Real

/-- A sequence that decreases at each successor converges to the infimum of its range
under the standard conditional completeness and infimum convergence assumptions. -/
theorem tendsto_atTop_sInf_range_of_succ_le {α : Type u} [TopologicalSpace α]
    [ConditionallyCompletePartialOrderInf α] [InfConvergenceClass α] {a : ℕ → α}
    (ha : ∀ n : ℕ, a (n + 1) ≤ a n) (hbdd : BddBelow (Set.range a)) :
    Tendsto a atTop (nhds (sInf (Set.range a))) := by
  simpa [sInf_range] using tendsto_atTop_ciInf (antitone_nat_of_succ_le ha) hbdd

namespace EReal

/-- Negation turns monotonicity on a set into antitonicity of the original EReal-valued function. -/
theorem monotoneOn_neg_iff_antitoneOn {D : Set ℝ} {f : ℝ → EReal} :
    MonotoneOn (fun ξ ↦ -f ξ) D ↔ AntitoneOn f D := by
  constructor
  · intro h ξ hξ η hη hξη
    exact EReal.neg_le_neg_iff.mp (h hξ hη hξη)
  · intro h ξ hξ η hη hξη
    exact EReal.neg_le_neg_iff.mpr (h hξ hη hξη)

/-- Negation turns strict monotonicity on a set into strict antitonicity of the original EReal-valued function. -/
theorem strictMonoOn_neg_iff_strictAntiOn {D : Set ℝ} {f : ℝ → EReal} :
    StrictMonoOn (fun ξ ↦ -f ξ) D ↔ StrictAntiOn f D := by
  constructor
  · intro h ξ hξ η hη hξη
    exact EReal.neg_lt_neg_iff.mp (h hξ hη hξη)
  · intro h ξ hξ η hη hξη
    exact EReal.neg_lt_neg_iff.mpr (h hξ hη hξη)

end EReal
