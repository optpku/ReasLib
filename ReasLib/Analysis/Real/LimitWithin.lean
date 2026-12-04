/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib
public import ReasLib.Analysis.MetricSpace.LimitAlongSet

/-!
# Limits within subsets of the real line

The epsilon–delta limit within a set is defined at a cluster point, using
punctured neighborhoods. Cluster points are characterized by closure and
convergent sequences, and limits are characterized by sequences or Mathlib's
`Tendsto` on the punctured neighborhood filter.

The module gives uniqueness, order and squeeze results, arithmetic rules,
and invariance under local agreement of the domain. At a cluster point from
both sides, a two-sided limit is equivalent to left and right limits with
the same value.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 3.1.
-/

open Filter Topology

@[expose] public section
namespace RealLimit

/-- For a set `S ⊆ ℝ`, a real number `x` is a cluster point of
`S` if for every `ε > 0` the punctured neighborhood `(x - ε, x + ε) ∩ S \ {x}`
is nonempty. -/
def IsClusterPoint (S : Set ℝ) (x : ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ((Set.Ioo (x - ε) (x + ε) ∩ S) \ {x}).Nonempty

/-- Cluster points admit a closure characterization for the punctured set. -/
lemma isClusterPoint_iff_mem_closure_diff (S : Set ℝ) (x : ℝ) :
    IsClusterPoint S x ↔ x ∈ closure (S \ {x}) := by
  classical
  constructor
  · intro hx
    refine (Metric.mem_closure_iff : x ∈ closure (S \ {x}) ↔ _).2 ?_
    intro ε hε
    obtain ⟨y, hy⟩ := hx hε
    rcases hy with ⟨⟨hyIoo, hyS⟩, hyx⟩
    rcases Set.mem_Ioo.1 hyIoo with ⟨hleft, hright⟩
    have hleft' : -ε < y - x := by
      have := sub_lt_sub_right hleft x
      simpa [sub_eq_add_neg] using this
    have hright' : y - x < ε := by
      have := sub_lt_sub_right hright x
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hy_ball : dist y x < ε := by
      simpa [Real.dist_eq] using (abs_lt.2 ⟨hleft', hright'⟩ : |y - x| < ε)
    have hy_ball' : dist x y < ε := by simpa [dist_comm] using hy_ball
    exact ⟨y, ⟨⟨hyS, hyx⟩, hy_ball'⟩⟩
  · intro hx
    refine fun ε hε => ?_
    obtain ⟨y, hySdiff, hy_ball⟩ :=
      (Metric.mem_closure_iff : x ∈ closure (S \ {x}) ↔ _).1 hx ε hε
    have hy_ball' : dist y x < ε := by simpa [dist_comm] using hy_ball
    have hy_abs : |y - x| < ε := by
      simpa [Real.dist_eq] using hy_ball'
    rcases hySdiff with ⟨hyS, hyx⟩
    rcases abs_lt.1 hy_abs with ⟨hleft, hright⟩
    have hleft' : x - ε < y := by
      have := add_lt_add_right hleft x
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hright' : y < x + ε := by
      have := add_lt_add_right hright x
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hyIoo : y ∈ Set.Ioo (x - ε) (x + ε) := ⟨hleft', hright'⟩
    exact ⟨y, ⟨⟨hyIoo, hyS⟩, hyx⟩⟩

/-- A real number `x` is a cluster point of `S ⊆ ℝ` iff
there exists a sequence `(xₙ)` with each `xₙ ∈ S`, `xₙ ≠ x`, and
`xₙ → x`. -/
lemma isClusterPoint_iff_exists_seq_tendsto (S : Set ℝ) (x : ℝ) :
    IsClusterPoint S x ↔
      ∃ u : ℕ → ℝ,
        (∀ n, u n ∈ S ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  constructor
  · intro hx
    let ε : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n =>
      one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    have hnonempty :
        ∀ n : ℕ,
          ((Set.Ioo (x - ε n) (x + ε n) ∩ S) \ {x}).Nonempty := fun n => by
      simpa [ε] using hx (hε_pos n)
    choose u hu using hnonempty
    have hu_mem : ∀ n, u n ∈ S := fun n => (hu n).1.2
    have hu_ne : ∀ n, u n ≠ x := fun n => by
      have hxmem : u n ∉ ({x} : Set ℝ) := (hu n).2
      simpa [Set.mem_singleton_iff] using hxmem
    have hu_dist :
        ∀ n, dist (u n) x < ε n := fun n => by
      have huIoo := (hu n).1.1
      rcases Set.mem_Ioo.1 huIoo with ⟨hleft, hright⟩
      have hleft' : -(ε n) < u n - x := by
        have := sub_lt_sub_right hleft x
        simpa [ε, sub_eq_add_neg] using this
      have hright' : u n - x < ε n := by
        have := sub_lt_sub_right hright x
        simpa [ε, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      simpa [Real.dist_eq] using (abs_lt.2 ⟨hleft', hright'⟩ : |u n - x| < ε n)
    refine ⟨u, ?_, ?_⟩
    · intro n
      exact ⟨hu_mem n, hu_ne n⟩
    · have hnonneg :
        ∀ n, 0 ≤ dist (u n) x := fun _ => dist_nonneg
      have hbound :
          ∀ n, dist (u n) x ≤ ε n := fun n => le_of_lt (hu_dist n)
      have hlim_dist :
          Tendsto (fun n => dist (u n) x) atTop (𝓝 (0 : ℝ)) :=
        Filter.Tendsto.squeeze tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          hnonneg hbound
      simpa [ε, tendsto_iff_dist_tendsto_zero] using hlim_dist
  · rintro ⟨u, hu_mem, hlim⟩
    refine fun ε hε => ?_
    have hx_ball : x ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, dist_self] using hε
    have h_event :
        (fun n => u n) ⁻¹' Metric.ball x ε ∈ atTop :=
      (_root_.tendsto_nhds.1 hlim) _ Metric.isOpen_ball hx_ball
    rcases eventually_atTop.1 h_event with ⟨N, hN⟩
    refine ⟨u N, ?_⟩
    have hball_mem : u N ∈ Metric.ball x ε := hN N (le_rfl)
    have hdist : dist (u N) x < ε := by
      simpa [Metric.mem_ball] using hball_mem
    have hy_abs : |u N - x| < ε := by
      simpa [Real.dist_eq] using hdist
    rcases abs_lt.1 hy_abs with ⟨hleft, hright⟩
    have hleft' : x - ε < u N := by
      have := add_lt_add_right hleft x
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hright' : u N < x + ε := by
      have := add_lt_add_right hright x
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hyIoo : u N ∈ Set.Ioo (x - ε) (x + ε) := ⟨hleft', hright'⟩
    have hy_mem : u N ∈ S := (hu_mem N).1
    have hy_ne : u N ≠ x := (hu_mem N).2
    have hy_ne_set : u N ∉ ({x} : Set ℝ) := by
      simpa [Set.mem_singleton_iff] using hy_ne
    exact ⟨⟨hyIoo, hy_mem⟩, hy_ne_set⟩

/-- A function `f : ℝ → ℝ` converges to `L` as `x` approaches
`c` within a set `S` if `c` is a cluster point of `S` and for every `ε > 0`
there is `δ > 0` such that for all `x ∈ S` with `x ≠ c` and `|x - c| < δ` we
have `|f x - L| < ε`. -/
def LimitWithin (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  IsClusterPoint S c ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε

/-- Given a cluster point and a radius, we can find a point of the set that
lies within that radius yet differs from the center. -/
lemma exists_mem_near_cluster {S : Set ℝ} {c δ : ℝ}
    (hc : IsClusterPoint S c) (hδ : 0 < δ) :
    ∃ x ∈ S, x ≠ c ∧ |x - c| < δ := by
  obtain ⟨x, hx⟩ := hc hδ
  rcases hx with ⟨⟨hxIoo, hxS⟩, hx_ne⟩
  refine ⟨x, hxS, ?_, ?_⟩
  · simpa [Set.mem_singleton_iff] using hx_ne
  · rcases Set.mem_Ioo.1 hxIoo with ⟨hleft, hright⟩
    have hleft' : -δ < x - c := by
      have := sub_lt_sub_right hleft c
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hright' : x - c < δ := by
      have := sub_lt_sub_right hright c
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    simpa [sub_eq_add_neg] using (abs_lt.2 ⟨hleft', hright'⟩ :
      |x - c| < δ)

/-- A quantitative triangle inequality specialized to halving an epsilon. -/
private lemma abs_sub_lt_of_add {a b c ε : ℝ} (h₁ : |a - b| < ε / 2)
    (h₂ : |b - c| < ε / 2) : |a - c| < ε := by
  have htriangle : |a - c| ≤ |a - b| + |b - c| := by
    have := abs_add_le (a - b) (b - c)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hsum : |a - b| + |b - c| < ε := by
    have := add_lt_add h₁ h₂
    have hhalf : ε / 2 + ε / 2 = ε := by ring
    simpa [hhalf] using this
  exact lt_of_le_of_lt htriangle hsum

/-- Membership in `S \ {c}` means membership in `S` and inequality to `c`. -/
lemma mem_diff_singleton_iff {S : Set ℝ} {x c : ℝ} :
    x ∈ S \ {c} ↔ x ∈ S ∧ x ≠ c := by
  simp [Set.mem_sdiff, Set.mem_singleton_iff]

/-- Convert `LimitWithin` to a `Tendsto` statement on `S \ {c}`. -/
lemma limitWithin_to_tendsto {S : Set ℝ} {f : ℝ → ℝ} {c L : ℝ} :
    LimitWithin S f c L → Tendsto f (𝓝[S \ {c}] c) (𝓝 L) := by
  intro h
  refine (Metric.tendsto_nhdsWithin_nhds.2 ?_)
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := h.2 hε
  refine ⟨δ, hδpos, ?_⟩
  intro x hxSdiff hx_dist
  rcases (mem_diff_singleton_iff).1 hxSdiff with ⟨hxS, hxne⟩
  have hxabs : |x - c| < δ := by
    simpa [Real.dist_eq] using hx_dist
  have hfxabs : |f x - L| < ε := hδ hxS hxne hxabs
  simpa [Real.dist_eq] using hfxabs

/-- Repackage a `Tendsto` statement on `S \ {c}` into eps-delta form. -/
lemma tendsto_to_limitWithin_epsdelta {S : Set ℝ} {f : ℝ → ℝ} {c L : ℝ} :
    Tendsto f (𝓝[S \ {c}] c) (𝓝 L) →
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  intro h ε hε
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.1 h) ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro x hxS hxne hxabs
  have hxSdiff : x ∈ S \ {c} := (mem_diff_singleton_iff).2 ⟨hxS, hxne⟩
  have hx_dist : dist x c < δ := by
    simpa [Real.dist_eq] using hxabs
  have hfx_dist : dist (f x) L < ε := hδ hxSdiff hx_dist
  simpa [Real.dist_eq] using hfx_dist

/-- Mathlib expresses this limit as a `Tendsto` statement toward the `nhdsWithin`
filter that omits the point `c`. -/
lemma limitWithin_iff_tendsto (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LimitWithin S f c L ↔ IsClusterPoint S c ∧ Tendsto f (𝓝[S \ {c}] c) (𝓝 L) := by
  constructor
  · intro h
    exact ⟨h.1, limitWithin_to_tendsto h⟩
  · rintro ⟨hc, hT⟩
    exact ⟨hc, tendsto_to_limitWithin_epsdelta hT⟩

/-- If `c` is a cluster point of `S ⊆ ℝ` and a function
`f : ℝ → ℝ` converges to some real number as `x` approaches `c` within `S`,
then that limit value is unique. -/
lemma limitWithin_unique (S : Set ℝ) (f : ℝ → ℝ) (c L₁ L₂ : ℝ)
    (h₁ : LimitWithin S f c L₁) (h₂ : LimitWithin S f c L₂) : L₁ = L₂ := by
  classical
  have hc : IsClusterPoint S c := h₁.1
  have h_abs :
      ∀ ⦃ε : ℝ⦄, 0 < ε → |L₁ - L₂| < ε := by
    intro ε hε
    have hε_half : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h₁.2 hε_half
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h₂.2 hε_half
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    obtain ⟨x, hxS, hx_ne, hx_lt⟩ := exists_mem_near_cluster hc hδ_pos
    have hx_lt₁ : |x - c| < δ₁ := lt_of_lt_of_le hx_lt (min_le_left _ _)
    have hx_lt₂ : |x - c| < δ₂ := lt_of_lt_of_le hx_lt (min_le_right _ _)
    have h₁bound : |f x - L₁| < ε / 2 := hδ₁ hxS hx_ne hx_lt₁
    have h₂bound : |f x - L₂| < ε / 2 := hδ₂ hxS hx_ne hx_lt₂
    have h₁bound' : |L₁ - f x| < ε / 2 := by simpa [abs_sub_comm] using h₁bound
    exact abs_sub_lt_of_add h₁bound' h₂bound
  have hzero : |L₁ - L₂| = 0 := by
    by_contra hpos
    have hpos' : 0 < |L₁ - L₂| :=
      lt_of_le_of_ne (abs_nonneg _) (by simpa [eq_comm] using hpos)
    exact lt_irrefl _ (h_abs hpos')
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- For `S ⊆ ℝ`, a cluster point `c` of `S`, a function `f : S → ℝ`,
and `L : ℝ`, we have `f(x) → L` as `x → c` iff for every sequence `(xₙ)` with
`xₙ ∈ S \ {c}` and `xₙ → c`, the sequence `(f xₙ)` converges to `L`. -/
lemma limitWithin_iff_seq_tendsto (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LimitWithin S f c L ↔
      IsClusterPoint S c ∧
        ∀ u : ℕ → ℝ,
          (∀ n, u n ∈ S \ {c}) →
          Tendsto u atTop (𝓝 c) →
          Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  classical
  constructor
  · intro hlimit
    refine ⟨hlimit.1, ?_⟩
    intro u hu_mem hu_tendsto
    refine (tendsto_nhds.2 ?_)
    intro s hs_open hL
    have hs : s ∈ 𝓝 L := hs_open.mem_nhds hL
    rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hε_pos, hball_subset⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hlimit.2 hε_pos
    have h_ball_u : (fun n => u n) ⁻¹' Metric.ball c δ ∈ atTop := by
      refine (tendsto_nhds.1 hu_tendsto) _ Metric.isOpen_ball ?_
      simpa [Metric.mem_ball, dist_self] using hδ_pos
    refine Filter.mem_of_superset h_ball_u ?_
    intro n hn
    have huS : u n ∈ S := (hu_mem n).1
    have hu_ne_set : u n ∉ ({c} : Set ℝ) := (hu_mem n).2
    have hu_ne : u n ≠ c := by
      simpa [Set.mem_singleton_iff] using hu_ne_set
    have hdist : dist (u n) c < δ := by
      simpa [Metric.mem_ball] using hn
    have habs : |u n - c| < δ := by
      simpa [Real.dist_eq, sub_eq_add_neg] using hdist
    have hf_bound : |f (u n) - L| < ε := hδ huS hu_ne habs
    have hf_ball : f (u n) ∈ Metric.ball L ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hf_bound
    exact hball_subset hf_ball
  · rintro ⟨hc, hseq⟩
    refine ⟨hc, ?_⟩
    intro ε hε
    classical
    by_contra hfail
    have hcounter :
        ∀ δ > 0,
          ∃ x, x ∈ S ∧ x ≠ c ∧ |x - c| < δ ∧ ε ≤ |f x - L| := by
      intro δ hδ
      have hneg :
          ¬ ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε := by
        intro hgood
        exact hfail ⟨δ, hδ, hgood⟩
      rcases not_forall.1 hneg with ⟨x, hx⟩
      have hxS : x ∈ S := by
        classical
        by_contra hxS
        have hx_imp : x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε := by
          intro hx_mem
          exact (hxS hx_mem).elim
        exact hx hx_imp
      have hnot₁ :
          ¬ (x ≠ c → |x - c| < δ → |f x - L| < ε) := by
        simpa [hxS] using hx
      have hx_ne : x ≠ c := by
        classical
        by_contra hx_ne
        have hx_imp : x ≠ c → |x - c| < δ → |f x - L| < ε := by
          intro hx_ne'
          exact (hx_ne' hx_ne).elim
        exact hnot₁ hx_imp
      have hnot₂ : ¬ (|x - c| < δ → |f x - L| < ε) := by
        simpa [hx_ne] using hnot₁
      have hx_lt : |x - c| < δ := by
        classical
        by_contra hx_lt
        have hx_imp : |x - c| < δ → |f x - L| < ε := by
          intro hx_lt'
          exact (hx_lt hx_lt').elim
        exact hnot₂ hx_imp
      have hnot₃ : ¬ (|f x - L| < ε) := by
        simpa [hx_lt] using hnot₂
      have hx_ge : ε ≤ |f x - L| := not_lt.1 hnot₃
      exact ⟨x, hxS, hx_ne, hx_lt, hx_ge⟩
    let δ : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1)
    have hδ_pos : ∀ n, 0 < δ n := fun n =>
      one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    have hx_exists :
        ∀ n,
          ∃ x, x ∈ S ∧ x ≠ c ∧ |x - c| < δ n ∧ ε ≤ |f x - L| :=
      fun n => hcounter (δ n) (hδ_pos n)
    choose u hu using hx_exists
    have hu_mem : ∀ n, u n ∈ S := fun n => (hu n).1
    have hu_ne : ∀ n, u n ≠ c := fun n => (hu n).2.1
    have hu_dist : ∀ n, |u n - c| < δ n := fun n => (hu n).2.2.1
    have hu_far : ∀ n, ε ≤ |f (u n) - L| := fun n => (hu n).2.2.2
    have hu_diff : ∀ n, u n ∈ S \ {c} := fun n =>
      ⟨hu_mem n, by simpa [Set.mem_singleton_iff] using hu_ne n⟩
    have hdist_lt : ∀ n, dist (u n) c < δ n := fun n =>
      by simpa [Real.dist_eq, sub_eq_add_neg] using hu_dist n
    have hdist_nonneg : ∀ n, 0 ≤ dist (u n) c := fun _ => dist_nonneg
    have hdist_le : ∀ n, dist (u n) c ≤ δ n := fun n => le_of_lt (hdist_lt n)
    have hδ_lim :
        Tendsto (fun n : ℕ => δ n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim_dist :
        Tendsto (fun n : ℕ => dist (u n) c) atTop (𝓝 (0 : ℝ)) :=
      Filter.Tendsto.squeeze tendsto_const_nhds hδ_lim hdist_nonneg hdist_le
    have hu_tendsto : Tendsto u atTop (𝓝 c) := by
      simpa [tendsto_iff_dist_tendsto_zero] using hlim_dist
    have hlim_f := hseq u hu_diff hu_tendsto
    have hball_mem : L ∈ Metric.ball L ε := by
      simpa [Metric.mem_ball, dist_self] using hε
    have hf_event :
        (fun n => f (u n)) ⁻¹' Metric.ball L ε ∈ atTop :=
      (tendsto_nhds.1 hlim_f) _ Metric.isOpen_ball hball_mem
    rcases eventually_atTop.1 hf_event with ⟨N, hN⟩
    have hf_lt : |f (u N) - L| < ε := by
      have : f (u N) ∈ Metric.ball L ε := hN N le_rfl
      simpa [Metric.mem_ball, Real.dist_eq] using this
    have hf_ge : ε ≤ |f (u N) - L| := hu_far N
    exact (not_lt_of_ge hf_ge) hf_lt

/-- If two real sequences converge and one bounds the other termwise,
then their limits respect the same inequality. -/
private lemma seq_limit_le {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : Tendsto a atTop (𝓝 L₁)) (hb : Tendsto b atTop (𝓝 L₂))
    (hmono : ∀ n, a n ≤ b n) :
    L₁ ≤ L₂ := by
  classical
  by_contra h
  have hlt : L₂ < L₁ := lt_of_not_ge h
  set δ := (L₁ - L₂) / 2 with hδ
  have hδ_def : δ = (L₁ - L₂) / 2 := hδ
  have hδ_pos : 0 < δ := by
    have : 0 < (L₁ - L₂) / 2 := div_pos (sub_pos.mpr hlt) (by norm_num)
    simpa [hδ_def] using this
  have hsub_eq : L₁ - (L₂ + δ) = δ := by
    calc
      L₁ - (L₂ + δ) = L₁ - L₂ - δ := by ring
      _ = L₁ - L₂ - (L₁ - L₂) / 2 := by
        simp [hδ_def]
      _ = (L₁ - L₂) / 2 := by ring
      _ = δ := by
        simp [hδ_def]
  have hLf_mem : L₁ ∈ Set.Ioi (L₂ + δ) := by
    have hdiff_pos : 0 < L₁ - (L₂ + δ) := by
      simpa [hsub_eq] using hδ_pos
    have : L₂ + δ < L₁ := sub_pos.1 hdiff_pos
    exact (Set.mem_Ioi).2 this
  have hLg_mem : L₂ ∈ Set.Iio (L₂ + δ) := by
    refine Set.mem_Iio.2 ?_
    have hlt' : L₂ < L₂ + δ := by
      simpa using add_lt_add_left hδ_pos L₂
    exact hlt'
  have ha_event :
      (fun n => a n) ⁻¹' Set.Ioi (L₂ + δ) ∈ atTop :=
    (tendsto_nhds.1 ha) _ isOpen_Ioi hLf_mem
  have hb_event :
      (fun n => b n) ⁻¹' Set.Iio (L₂ + δ) ∈ atTop :=
    (tendsto_nhds.1 hb) _ isOpen_Iio hLg_mem
  obtain ⟨Na, hNa⟩ := eventually_atTop.1 ha_event
  obtain ⟨Nb, hNb⟩ := eventually_atTop.1 hb_event
  let N := max Na Nb
  have hNa' : Na ≤ N := le_max_left _ _
  have hNb' : Nb ≤ N := le_max_right _ _
  have hgt : L₂ + δ < a N :=
    Set.mem_Ioi.1 (hNa N hNa')
  have hlt' : b N < L₂ + δ :=
    Set.mem_Iio.1 (hNb N hNb')
  have hcontr : ¬ a N ≤ b N :=
    not_le_of_gt ((lt_trans hlt' hgt))
  exact hcontr (hmono N)


/-- If `c` is a cluster point of `S ⊆ ℝ`, `f, g : ℝ → ℝ`
have limits `L_f, L_g` as `x → c` within `S`, and `f x ≤ g x` for all
`x ∈ S \ {c}`, then `L_f ≤ L_g`. -/
lemma limitWithin_le_of_le {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg)
    (hfg : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → f x ≤ g x) :
    Lf ≤ Lg := by
  classical
  have hc : IsClusterPoint S c := hf.1
  obtain ⟨x, hxS, hx_lim⟩ :=
    (isClusterPoint_iff_exists_seq_tendsto S c).mp hc
  have hx_mem : ∀ n, x n ∈ S \ {c} := fun n =>
    ⟨(hxS n).1, by simpa [Set.mem_singleton_iff] using (hxS n).2⟩
  have hf_seq :=
    ((limitWithin_iff_seq_tendsto S f c Lf).mp hf).2 x hx_mem hx_lim
  have hg_seq :=
    ((limitWithin_iff_seq_tendsto S g c Lg).mp hg).2 x hx_mem hx_lim
  have hpointwise : ∀ n, f (x n) ≤ g (x n) := fun n =>
    hfg (hxS n).1 (hxS n).2
  exact seq_limit_le hf_seq hg_seq hpointwise

/-- If `c` is a cluster point of `S ⊆ ℝ`, `f : ℝ → ℝ` has a
limit `L` as `x → c` within `S`, and `a ≤ f x ≤ b` for all `x ∈ S \ {c}`, then
`a ≤ L ≤ b`. -/
lemma limitWithin_mem_interval {S : Set ℝ} {c L a b : ℝ} {f : ℝ → ℝ}
    (hlim : LimitWithin S f c L)
    (hbounds : ∀ ⦃x : ℝ⦄, x ∈ S \ {c} → a ≤ f x ∧ f x ≤ b) :
    a ≤ L ∧ L ≤ b := by
  have hcluster : IsClusterPoint S c := hlim.1
  have hconst_a : LimitWithin S (fun _ => a) c a := by
    refine (limitWithin_iff_tendsto S (fun _ => a) c a).2 ?_
    refine ⟨hcluster, ?_⟩
    simpa using (tendsto_const_nhds : Tendsto (fun _ => a) (𝓝[S \ {c}] c) (𝓝 a))
  have hconst_b : LimitWithin S (fun _ => b) c b := by
    refine (limitWithin_iff_tendsto S (fun _ => b) c b).2 ?_
    refine ⟨hcluster, ?_⟩
    simpa using (tendsto_const_nhds : Tendsto (fun _ => b) (𝓝[S \ {c}] c) (𝓝 b))
  have hle : a ≤ L := by
    refine limitWithin_le_of_le (f := fun _ => a) (g := f) hconst_a hlim ?_
    intro x hxS hxne
    have hx : x ∈ S \ {c} := (mem_diff_singleton_iff).2 ⟨hxS, hxne⟩
    exact (hbounds hx).1
  have hge : L ≤ b := by
    refine limitWithin_le_of_le (f := f) (g := fun _ => b) hlim hconst_b ?_
    intro x hxS hxne
    have hx : x ∈ S \ {c} := (mem_diff_singleton_iff).2 ⟨hxS, hxne⟩
    exact (hbounds hx).2
  exact ⟨hle, hge⟩

/-- Corollary 3.1.11 (squeeze theorem): Let `S ⊆ ℝ` and `c` be a cluster point
of `S`. If `f, g, h : ℝ → ℝ` satisfy `f x ≤ g x ≤ h x` for all `x ∈ S \ {c}`
and `f` and `h` both have limit `L` as `x → c` within `S`, then `g` also has
limit `L` as `x → c` within `S`. -/
lemma limitWithin_squeeze {S : Set ℝ} {c L : ℝ} {f g h : ℝ → ℝ}
    (hf : LimitWithin S f c L) (hh : LimitWithin S h c L)
    (hfg : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → f x ≤ g x)
    (hgh : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → g x ≤ h x) :
    LimitWithin S g c L := by
  classical
  refine (limitWithin_iff_seq_tendsto S g c L).2 ?_
  refine ⟨hf.1, ?_⟩
  intro u hu_mem hu_tendsto
  have hf_seq :=
    ((limitWithin_iff_seq_tendsto S f c L).1 hf).2 u hu_mem hu_tendsto
  have hh_seq :=
    ((limitWithin_iff_seq_tendsto S h c L).1 hh).2 u hu_mem hu_tendsto
  have hfg_seq : ∀ n, f (u n) ≤ g (u n) := by
    intro n
    have hxS : u n ∈ S := (hu_mem n).1
    have hxne : u n ≠ c := by
      have hxne' : u n ∉ ({c} : Set ℝ) := (hu_mem n).2
      simpa [Set.mem_singleton_iff] using hxne'
    exact hfg hxS hxne
  have hgh_seq : ∀ n, g (u n) ≤ h (u n) := by
    intro n
    have hxS : u n ∈ S := (hu_mem n).1
    have hxne : u n ≠ c := by
      have hxne' : u n ∉ ({c} : Set ℝ) := (hu_mem n).2
      simpa [Set.mem_singleton_iff] using hxne'
    exact hgh hxS hxne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hf_seq hh_seq hfg_seq hgh_seq

/-- Let `S ⊆ ℝ` and `c` be a cluster point of `S`. If
`f, g : ℝ → ℝ` have limits as `x → c` within `S`, then (i) the limit of
`f + g` equals the sum of the limits, (ii) the limit of `f - g` equals the
difference of the limits, (iii) the limit of `f * g` equals the product of the
limits, and (iv) if the limit of `g` is nonzero and `g x ≠ 0` for all
`x ∈ S \ {c}`, then the limit of `f / g` equals the quotient of the limits. -/
lemma limitWithin_add {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x + g x) c (Lf + Lg) := by
  have hfT : Tendsto f (𝓝[S \ {c}] c) (𝓝 Lf) :=
    (limitWithin_iff_tendsto S f c Lf).1 hf |>.2
  have hgT : Tendsto g (𝓝[S \ {c}] c) (𝓝 Lg) :=
    (limitWithin_iff_tendsto S g c Lg).1 hg |>.2
  refine (limitWithin_iff_tendsto S (fun x => f x + g x) c (Lf + Lg)).2 ?_
  refine ⟨hf.1, ?_⟩
  simpa using (Filter.Tendsto.add hfT hgT)

lemma limitWithin_sub {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x - g x) c (Lf - Lg) := by
  have hfT : Tendsto f (𝓝[S \ {c}] c) (𝓝 Lf) :=
    (limitWithin_iff_tendsto S f c Lf).1 hf |>.2
  have hgT : Tendsto g (𝓝[S \ {c}] c) (𝓝 Lg) :=
    (limitWithin_iff_tendsto S g c Lg).1 hg |>.2
  have hneg : Tendsto (fun x => -g x) (𝓝[S \ {c}] c) (𝓝 (-Lg)) :=
    Filter.Tendsto.neg hgT
  refine (limitWithin_iff_tendsto S (fun x => f x - g x) c (Lf - Lg)).2 ?_
  refine ⟨hf.1, ?_⟩
  have hsum : Tendsto (fun x => f x + -g x) (𝓝[S \ {c}] c) (𝓝 (Lf + -Lg)) :=
    Filter.Tendsto.add hfT hneg
  simpa [sub_eq_add_neg] using hsum

lemma limitWithin_mul {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg) :
    LimitWithin S (fun x => f x * g x) c (Lf * Lg) := by
  have hfT : Tendsto f (𝓝[S \ {c}] c) (𝓝 Lf) :=
    (limitWithin_iff_tendsto S f c Lf).1 hf |>.2
  have hgT : Tendsto g (𝓝[S \ {c}] c) (𝓝 Lg) :=
    (limitWithin_iff_tendsto S g c Lg).1 hg |>.2
  refine (limitWithin_iff_tendsto S (fun x => f x * g x) c (Lf * Lg)).2 ?_
  refine ⟨hf.1, ?_⟩
  simpa using (Filter.Tendsto.mul hfT hgT)

lemma limitWithin_div {S : Set ℝ} {c Lf Lg : ℝ} {f g : ℝ → ℝ}
    (hf : LimitWithin S f c Lf) (hg : LimitWithin S g c Lg)
    (hg0 : ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → g x ≠ 0) (hL0 : Lg ≠ 0) :
    LimitWithin S (fun x => f x / g x) c (Lf / Lg) := by
  have hg0' := hg0
  have hfT : Tendsto f (𝓝[S \ {c}] c) (𝓝 Lf) :=
    (limitWithin_iff_tendsto S f c Lf).1 hf |>.2
  have hgT : Tendsto g (𝓝[S \ {c}] c) (𝓝 Lg) :=
    (limitWithin_iff_tendsto S g c Lg).1 hg |>.2
  refine (limitWithin_iff_tendsto S (fun x => f x / g x) c (Lf / Lg)).2 ?_
  refine ⟨hf.1, ?_⟩
  change Tendsto (f / g) (𝓝[S \ {c}] c) (𝓝 (Lf / Lg))
  exact Filter.Tendsto.div hfT hgT hL0

/-- If `S ⊆ ℝ`, `c` is a cluster point of `S`, and the limit
`lim_{x → c, x ∈ S} f x` exists for a function `f : ℝ → ℝ`, then the limit of
`|f x|` as `x → c` within `S` equals the absolute value of the limit of `f`. -/
lemma limitWithin_abs {S : Set ℝ} {c L : ℝ} {f : ℝ → ℝ}
    (hlim : LimitWithin S f c L) :
    LimitWithin S (fun x => |f x|) c |L| := by
  have hfT : Tendsto f (𝓝[S \ {c}] c) (𝓝 L) :=
    (limitWithin_iff_tendsto S f c L).1 hlim |>.2
  refine (limitWithin_iff_tendsto S (fun x => |f x|) c |L|).2 ?_
  refine ⟨hlim.1, ?_⟩
  have hcont : Tendsto (fun x : ℝ => |x|) (𝓝 L) (𝓝 |L|) := by
    simpa using
      (continuous_abs.continuousAt : ContinuousAt (fun x : ℝ => |x|) L).tendsto
  exact hcont.comp hfT

/-- Proposition 3.1.15(i): If `A ⊆ S ⊆ ℝ` agree with `S` on a punctured
neighborhood of `c` (i.e., there exists `α > 0` with `(A \ {c}) ∩ (c-α, c+α) =
(S \ {c}) ∩ (c-α, c+α)`), then `c` is a cluster point of `A` iff it is a cluster
point of `S`. -/
lemma clusterPoint_iff_of_local_agree
    {S A : Set ℝ} {c α : ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α)) :
    IsClusterPoint A c ↔ IsClusterPoint S c := by
  constructor
  · intro hA_cluster ε hε
    let δ := min ε α
    have hδ_pos : 0 < δ := lt_min hε hα
    have hδ_le : δ ≤ α := min_le_right ε α
    have ⟨x, hx⟩ := hA_cluster hδ_pos
    rcases hx with ⟨hxIooA, hx_ne⟩
    rcases hxIooA with ⟨hx_small, hxA⟩
    have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
      have hleft : c - α < x := lt_of_le_of_lt (sub_le_sub_left hδ_le c) hx_small.1
      have hright : x < c + α :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le c)
      exact Set.mem_Ioo.2 ⟨hleft, hright⟩
    have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      exact ⟨⟨hxA, hx_ne⟩, hx_big⟩
    have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      rwa [hA] at hxA_big
    have hδ_le' : δ ≤ ε := min_le_left ε α
    have hIoo_small : x ∈ Set.Ioo (c - δ) (c + δ) := hx_small
    have ⟨hxS_diff, _⟩ := hxS_big
    have ⟨hS_mem, _⟩ := hxS_diff
    have hIoo_big : x ∈ Set.Ioo (c - ε) (c + ε) := by
      have hleft_big : c - ε < x := by
        have hneg : -ε ≤ -δ := neg_le_neg hδ_le'
        have hleft_le := add_le_add_left hneg c
        have hleft_le' : c - ε ≤ c - δ := by
          simpa [sub_eq_add_neg, add_comm] using hleft_le
        exact lt_of_le_of_lt hleft_le' hx_small.1
      have hright_big : x < c + ε :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le' c)
      exact Set.mem_Ioo.2 ⟨hleft_big, hright_big⟩
    have hset : x ∈ (Set.Ioo (c - ε) (c + ε) ∩ S) \ {c} := by
      constructor
      · constructor
        · exact hIoo_big
        · exact hS_mem
      · exact hx_ne
    exact ⟨x, hset⟩
  · intro hS_cluster ε hε
    let δ := min ε α
    have hδ_pos : 0 < δ := lt_min hε hα
    have hδ_le : δ ≤ α := min_le_right ε α
    have ⟨x, hx⟩ := hS_cluster hδ_pos
    rcases hx with ⟨hxIooS, hx_ne⟩
    rcases hxIooS with ⟨hx_small, hxS⟩
    have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
      have hleft : c - α < x := lt_of_le_of_lt (sub_le_sub_left hδ_le c) hx_small.1
      have hright : x < c + α :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le c)
      exact Set.mem_Ioo.2 ⟨hleft, hright⟩
    have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      exact ⟨⟨hxS, hx_ne⟩, hx_big⟩
    have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      rwa [Eq.symm hA] at hxS_big
    have hδ_le' : δ ≤ ε := min_le_left ε α
    have hIoo_small : x ∈ Set.Ioo (c - δ) (c + δ) := hx_small
    have ⟨hxA_diff, _⟩ := hxA_big
    have ⟨hA_mem, _⟩ := hxA_diff
    have hIoo_big : x ∈ Set.Ioo (c - ε) (c + ε) := by
      have hleft_big : c - ε < x := by
        have hneg : -ε ≤ -δ := neg_le_neg hδ_le'
        have hleft_le := add_le_add_left hneg c
        have hleft_le' : c - ε ≤ c - δ := by
          simpa [sub_eq_add_neg, add_comm] using hleft_le
        exact lt_of_le_of_lt hleft_le' hx_small.1
      have hright_big : x < c + ε :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le' c)
      exact Set.mem_Ioo.2 ⟨hleft_big, hright_big⟩
    have hset : x ∈ (Set.Ioo (c - ε) (c + ε) ∩ A) \ {c} := by
      constructor
      · constructor
        · exact hIoo_big
        · exact hA_mem
      · exact hx_ne
    exact ⟨x, hset⟩

/-- The ε–δ condition for the limit within `S` implies the corresponding
condition within `A` provided the sets coincide on a punctured neighborhood of
`c`. -/
lemma limitWithin_imp_of_local_agree
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (hlim : ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cond⟩ := hlim hε
  let δ' := min δ α
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hα
  have hδ'_α : δ' ≤ α := min_le_right _ _
  have hδ'_δ : δ' ≤ δ := min_le_left _ _
  refine ⟨δ', hδ'_pos, ?_⟩
  intro x hxA hx_ne hx_lt
  have hx_small : x ∈ Set.Ioo (c - δ') (c + δ') := by
    have habs := abs_lt.1 hx_lt
    have hleft_small : c - δ' < x := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
        using add_lt_add_right habs.1 c
    have hright_small : x < c + δ' := by
      simpa [add_comm, add_left_comm, add_assoc]
        using add_lt_add_right habs.2 c
    exact Set.mem_Ioo.2 ⟨hleft_small, hright_small⟩
  have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
    have ⟨hleft_small, hright_small⟩ := Set.mem_Ioo.1 hx_small
    have hleft : c - α < x :=
      lt_of_le_of_lt (sub_le_sub_left hδ'_α c) hleft_small
    have hright : x < c + α :=
      lt_of_lt_of_le hright_small
        (by simpa [add_comm, add_left_comm, add_assoc]
            using add_le_add_left hδ'_α c)
    exact Set.mem_Ioo.2 ⟨hleft, hright⟩
  have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) :=
    ⟨⟨hxA, hx_ne⟩, hx_big⟩
  have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
    rwa [hA] at hxA_big
  have hxS_diff : x ∈ S \ {c} := hxS_big.1
  have hS_mem : x ∈ S := hxS_diff.1
  have hδ_lt : |x - c| < δ := lt_of_lt_of_le hx_lt hδ'_δ
  exact hδ_cond hS_mem hx_ne hδ_lt

/-- Proposition 3.1.15(ii): Under the same local agreement near `c` and assuming
`c` is a cluster point of `S`, the limit of `f` along `S` at `c` equals that of
its restriction to `A`. -/
lemma limitWithin_iff_of_local_agree
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (_ : IsClusterPoint S c) :
    LimitWithin S f c L ↔ LimitWithin A f c L := by
  have h_cluster :
      IsClusterPoint S c ↔ IsClusterPoint A c :=
    (clusterPoint_iff_of_local_agree hα hA).symm
  have h_tendsto :
      (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) ↔
        (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε) := by
    constructor
    · exact limitWithin_imp_of_local_agree hα hA
    · exact limitWithin_imp_of_local_agree hα hA.symm
  exact and_congr h_cluster h_tendsto

/-- For a function `f : ℝ → ℝ`, the right-hand limit of `f`
at `c` along a set `S` is the limit of the restriction of `f` to `S ∩ (c, ∞)`
as `x → c`. The left-hand limit is defined analogously using `S ∩ (-∞, c)`. -/
def RightLimitWithin (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  LimitWithin (S ∩ Set.Ioi c) f c L

/-- The left-hand limit of `f` at `c` along `S`, given by restricting to
`S ∩ (-∞, c)` and taking the limit as `x → c`. -/
def LeftLimitWithin (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) : Prop :=
  LimitWithin (S ∩ Set.Iio c) f c L

/-- Right-hand limits coincide with mathlib's `Tendsto` along the `𝓝` within
the right half-neighborhood. -/
lemma rightLimitWithin_iff_tendsto (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    RightLimitWithin S f c L ↔
      IsClusterPoint (S ∩ Set.Ioi c) c ∧
        Tendsto f (𝓝[S ∩ Set.Ioi c] c) (𝓝 L) := by
  simpa [RightLimitWithin] using
    (limitWithin_iff_tendsto (S := S ∩ Set.Ioi c) (f := f) c L)

/-- Left-hand limits coincide with mathlib's `Tendsto` along the `𝓝` within
the left half-neighborhood. -/
lemma leftLimitWithin_iff_tendsto (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    LeftLimitWithin S f c L ↔
      IsClusterPoint (S ∩ Set.Iio c) c ∧
        Tendsto f (𝓝[S ∩ Set.Iio c] c) (𝓝 L) := by
  simpa [LeftLimitWithin] using
    (limitWithin_iff_tendsto (S := S ∩ Set.Iio c) (f := f) c L)

/-- If `c` is a cluster point of both `S ∩ (-∞, c)` and
`S ∩ (c, ∞)`, then `c` is a cluster point of `S`, and `f(x) → L` as `x → c`
within `S` iff both the left-hand and right-hand limits along `S` equal `L`. -/
lemma limitWithin_iff_left_right {S : Set ℝ} {c L : ℝ} {f : ℝ → ℝ}
    (hleft : IsClusterPoint (S ∩ Set.Iio c) c)
    (hright : IsClusterPoint (S ∩ Set.Ioi c) c) :
    IsClusterPoint S c ∧
      (LimitWithin S f c L ↔
        LeftLimitWithin S f c L ∧ RightLimitWithin S f c L) := by
  have hSc : IsClusterPoint S c := by
    intro ε hε
    rcases hright hε with ⟨x, hx⟩
    rcases hx with ⟨hx_inner, hx_ne⟩
    rcases hx_inner with ⟨hx_Ioo, hx_SIoi⟩
    have hset : x ∈ (Set.Ioo (c - ε) (c + ε) ∩ S) \ {c} := by
      constructor
      · constructor
        · exact hx_Ioo
        · exact hx_SIoi.1
      · exact hx_ne
    exact ⟨x, hset⟩
  have limit_iff :
      LimitWithin S f c L ↔
        LimitWithin (S ∩ Set.Iio c) f c L ∧ LimitWithin (S ∩ Set.Ioi c) f c L := by
    refine
      ⟨fun hf =>
        ⟨⟨hleft, fun ε hε => by
            rcases hf.2 hε with ⟨δ, hδpos, hδ⟩
            use δ, hδpos
            intro x hxs hxc hlt
            exact hδ (hxs.1) hxc hlt⟩,
        ⟨hright, fun ε hε => by
            rcases hf.2 hε with ⟨δ, hδpos, hδ⟩
            use δ, hδpos
            intro x hxs hxc hlt
            exact hδ (hxs.1) hxc hlt⟩⟩,
       fun ⟨hl, hr⟩ =>
        ⟨hSc, fun ε hε => by
            rcases hl.2 hε with ⟨δl, hδl_pos, hδl⟩
            rcases hr.2 hε with ⟨δr, hδr_pos, hδr⟩
            let δ := min δl δr
            have hδ_pos : 0 < δ := lt_min hδl_pos hδr_pos
            use δ, hδ_pos
            intro x hxs hxc hdist
            have hcases := lt_or_gt_of_ne hxc
            rcases hcases with hlt | hgt
            · have hxs_left : x ∈ S ∩ Set.Iio c := ⟨hxs, hlt⟩
              have hdist' : |x - c| < δl := lt_of_lt_of_le hdist (min_le_left _ _)
              exact hδl hxs_left hxc hdist'
            · have hxs_right : x ∈ S ∩ Set.Ioi c := ⟨hxs, hgt⟩
              have hdist' : |x - c| < δr := lt_of_lt_of_le hdist (min_le_right _ _)
              exact hδr hxs_right hxc hdist'⟩⟩
  exact ⟨hSc, by simpa [LeftLimitWithin, RightLimitWithin] using limit_iff⟩


end RealLimit
end
