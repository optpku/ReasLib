/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu

Uses the Euclidean volume argument of Yuanhe Zhang, Jason D. Lee and Fanghui Liu,
SLT/CoveringNumber.lean, commit d0f506f0a695018265dccb33bcb05e2f5ca1c876.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import ReasLib.MeasureTheory.Integral.Sublevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Metric.Packing

@[expose] public section

/-!
# Packing estimates from Haar volume

An indexed family with mutual distances at least twice the packing radius
gives disjoint open balls, even at equality. Centers on a sphere allow the
inner ball to be discarded, saving one power in the cardinality estimate.
No finiteness or countability assumption on the family is needed.
-/

open MeasureTheory Metric Module MeasureTheory.Measure Function
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Count disjoint sets of mass at least m in a common region. -/
theorem encard_mul_le_measure_of_disjoint {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set I} {B : I → Set X} {U : Set X} {m : ℝ≥0∞}
    (hm : ∀ i ∈ S, m ≤ μ (B i)) (hb : ∀ i ∈ S, MeasurableSet (B i))
    (hd : S.Pairwise (Disjoint on B)) (hu : ∀ i ∈ S, B i ⊆ U) :
    (S.encard : ℝ≥0∞) * m ≤ μ U := by
  calc
    _ = ∑' _ : S, m := by rw [ENNReal.tsum_const, ENat.card_coe_set_eq]
    _ ≤ ∑' i : S, μ (B i) := ENNReal.tsum_le_tsum fun i => hm _ i.property
    _ ≤ μ (⋃ i : S, B i) :=
      tsum_meas_le_meas_iUnion_of_disjoint μ (fun i => hb _ i.property) hd.subtype
    _ ≤ μ U := measure_mono (Set.iUnion_subset fun i => hu _ i.property)

end MeasureTheory

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Set I} {f : I → V} {r m R : ℝ} {c : V}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem MeasureTheory.Measure.encard_mul_ball_le_of_separated
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hf : S.Pairwise fun i j => 2 * r ≤ dist (f i) (f j))
    {U : Set V} (hU : ∀ i ∈ S, ball (f i) r ⊆ U) :
    (S.encard : ℝ≥0∞) * μ (ball 0 r) ≤ μ U := by
  refine encard_mul_le_measure_of_disjoint (B := fun i => ball (f i) r)
    (fun i _ => (μ.addHaar_ball_center (f i) r).ge) (fun _ _ => measurableSet_ball) ?_ hU
  exact fun _ hi _ hj hne => ball_disjoint_ball (by simpa [two_mul] using hf hi hj hne)

namespace Metric

/-- The volume bound for a family with separation at least m inside a closed ball. -/
theorem encard_le_of_separated_closedBall (hm : 0 < m) (hR : 0 ≤ R)
    (hf : S.Pairwise fun i j => m ≤ dist (f i) (f j))
    (hs : ∀ i ∈ S, dist (f i) c ≤ R) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) := by
  borelize V
  have hr : 0 < m / 2 := by positivity
  refine (ENNReal.mul_le_mul_iff_left (measure_ball_pos addHaar (0 : V) hr).ne'
    measure_ball_ne_top).mp ?_
  rw [← addHaar.addHaar_ball_mul_of_pos c (by positivity : 0 < 1 + 2 * R / m),
    show (1 + 2 * R / m) * (m / 2) = R + m / 2 by field_simp; ring]
  refine addHaar.encard_mul_ball_le_of_separated (f := f) (by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]) ?_
  intro i hi x hx
  rw [mem_ball] at hx ⊢
  linarith [dist_triangle x (f i) c, hs i hi]

/-- A spherical shell estimate for a family of points on a sphere of radius R. -/
theorem encard_le_of_separated_sphere [Nontrivial V] (hr : 0 < r) (hR : 0 ≤ R)
    (hf : S.Pairwise fun i j => 2 * r ≤ dist (f i) (f j))
    (hs : ∀ i ∈ S, dist (f i) c = R) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal
      (((R + r) / r) ^ finrank ℝ V - (max (R - r) 0 / r) ^ finrank ℝ V) := by
  borelize V
  have h : ∀ i ∈ S, ball (f i) r ⊆ ball c (R + r) \ ball c (max (R - r) 0) := by
    intro i hi x hx
    rw [mem_ball] at hx
    refine ⟨mem_ball.mpr ?_, mt mem_ball.mp (not_lt.mpr (max_le ?_ dist_nonneg))⟩
    · linarith [dist_triangle x (f i) c, hs i hi]
    · linarith [dist_triangle (f i) x c, hs i hi, dist_comm (f i) x]
  have hbox := addHaar.encard_mul_ball_le_of_separated hf h
  rw [measure_sdiff (ball_subset_ball (max_le (by linarith) (by positivity)))
    measurableSet_ball.nullMeasurableSet measure_ball_ne_top] at hbox
  refine (ENNReal.mul_le_mul_iff_left (measure_ball_pos addHaar (0 : V) hr).ne'
    measure_ball_ne_top).mp ?_
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.sub_mul (fun _ _ => measure_ball_ne_top),
    ← addHaar.addHaar_ball_mul c (by positivity : 0 ≤ (R + r) / r),
    ← addHaar.addHaar_ball_mul c (by positivity : 0 ≤ max (R - r) 0 / r),
    div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne']
  exact hbox

/-- In dimension three, the shell volume gives quadratic growth at every scale. -/
theorem encard_le_of_separated_sphere_three [Nontrivial V] (hV : finrank ℝ V = 3)
    (hr : 0 < r) (hR : 0 ≤ R)
    (hf : S.Pairwise fun i j => 2 * r ≤ dist (f i) (f j))
    (hs : ∀ i ∈ S, dist (f i) c = R) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 + 6 * (R / r) ^ 2) := by
  refine (encard_le_of_separated_sphere hr hR hf hs).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hV]
  calc
    _ ≤ ((R + r) / r) ^ 3 - ((R - r) / r) ^ 3 := by
      exact sub_le_sub_left ((show Odd 3 by decide).strictMono_pow.monotone
        (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)) _
    _ = _ := by field_simp; ring

theorem card_le_of_separated_sphere_three [Nontrivial V] (hV : finrank ℝ V = 3)
    (hr : 0 < r) (hR : 0 ≤ R) (hf : Pairwise fun i j => 2 * r ≤ dist (f i) (f j))
    (hs : ∀ i, dist (f i) c = R) [Finite I] :
    Nat.card I ≤ ⌊2 + 6 * (R / r) ^ 2⌋₊ := by
  have h := encard_le_of_separated_sphere_three hV hr hR (f := f)
    (S := Set.univ) (hf.set_pairwise _) (fun i _ => hs i)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  apply Nat.le_floor
  rw [Set.encard_univ, ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

variable {ε : ℝ≥0}

/-- Internal packing number of any subset of a closed ball, including dimension zero. -/
theorem packingNumber_le_of_subset_closedBall {A : Set V} (hR : 0 ≤ R)
    (hε : 0 < ε) (hA : A ⊆ closedBall c R) :
    (packingNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * R / ε) ^ finrank ℝ V) := by
  have hfin := packingNumber_ne_top_of_totallyBounded hε.ne'
    ((isCompact_closedBall c R).totallyBounded.subset hA)
  rw [← encard_maximalSeparatedSet hfin]
  refine encard_le_of_separated_closedBall (f := id) (c := c) hε hR ?_
    (fun _ hx => mem_closedBall.mp (hA (maximalSeparatedSet_subset hx)))
  exact fun _ hx _ hy hne =>
    (isSeparated_iff_pairwise_dist.mp isSeparated_maximalSeparatedSet hx hy hne).le

/-- Finite form of the Haar packing bound. -/
theorem finset_card_le_of_isSeparated_closedBall {t : Finset V}
    (hR : 0 ≤ R) (hε : 0 < ε) (hsub : (t : Set V) ⊆ closedBall c R)
    (hsep : IsSeparated (ε : ℝ≥0∞) (t : Set V)) :
    (t.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ finrank ℝ V := by
  have h := encard_le_of_separated_closedBall (f := id) (c := c) (S := (t : Set V))
    (m := ε) hε hR (fun _ hx _ hy hne => (isSeparated_iff_pairwise_dist.mp hsep hx hy hne).le)
    (fun _ hx => mem_closedBall.mp (hsub hx))
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + 2 * R / (ε : ℝ)) ^ finrank ℝ V)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- A finite net on a two-dimensional sphere in any three-dimensional normed space,
with centers on the sphere and an explicit quadratic bound. -/
theorem exists_finset_cover_sphere_three [Nontrivial V] (hV : finrank ℝ V = 3)
    (c : V) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ t : Finset (sphere c R), t.card ≤ ⌊2 + 6 * (R / r) ^ 2⌋₊ ∧
      ∀ x : sphere c R, ∃ y ∈ t, dist x y ≤ 2 * r := by
  let ε : ℝ≥0 := ⟨2 * r, by positivity⟩
  have hε : 0 < ε := show 0 < 2 * r by positivity
  obtain ⟨t, _, hsep, hcover⟩ := exists_finset_pairwise_dist_cover (s := Set.univ)
    (X := sphere c R) hε.ne' isCompact_univ.totallyBounded
  refine ⟨t, ?_, fun x => hcover x (Set.mem_univ _)⟩
  have h := card_le_of_separated_sphere_three hV hr hR (f := fun i : t => (i.val : V))
    (c := c) (fun i j hij => (hsep i.property j.property (fun he => hij (Subtype.ext he))).le)
    (fun i => mem_sphere.mp i.val.property)
  simpa using h


/-- Summability with the exact exponent from the packing dimension. A weight
is allowed to grow faster than the distance from the center. -/
theorem tsum_rpow_neg_le_of_separated {p : ℝ} {u : I → ℝ}
    (hm : 0 < m) (hR : 0 ≤ R) (hf : Pairwise fun i j => m ≤ dist (f i) (f j))
    (hu : ∀ i, 1 ≤ u i) (hb : ∀ i, dist (f i) c ≤ R * u i) (hp : finrank ℝ V < p) :
    Summable (fun i => u i ^ (-p)) ∧
      (∑' i, u i ^ (-p)) ≤ (1 + 2 * R / m) ^ finrank ℝ V * (p / (p - finrank ℝ V)) := by
  refine tsum_rpow_neg_le_of_encard_le hu (by positivity) hp (by positivity) ?_
  intro t ht
  have ht0 := zero_lt_one.trans_le ht
  refine (encard_le_of_separated_closedBall hm (mul_nonneg hR ht0.le)
    (hf.set_pairwise _) (c := c)
    (fun i hi => (hb i).trans (mul_le_mul_of_nonneg_left hi hR))).trans ?_
  rw [Real.rpow_natCast, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [add_mul, one_mul, show 2 * R / m * t = 2 * (R * t) / m by ring]
  exact add_le_add_left ht _

/-- Negative moments of distances from an arbitrary point of a normed space. -/
theorem tsum_dist_rpow_neg_le_of_separated {p : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hf : Pairwise fun i j => m ≤ dist (f i) (f j))
    (hb : ∀ i, r ≤ dist (f i) c) (hp : finrank ℝ V < p) :
    Summable (fun i => dist (f i) c ^ (-p)) ∧
      (∑' i, dist (f i) c ^ (-p)) ≤
        (1 + 2 * r / m) ^ finrank ℝ V * (p / (p - finrank ℝ V)) * r ^ (-p) := by
  let u (i : I) := dist (f i) c / r
  obtain ⟨hs, h⟩ := tsum_rpow_neg_le_of_separated hm hr.le hf (u := u)
    (fun i => (one_le_div hr).mpr (hb i)) (c := c)
    (fun i => (mul_div_cancel₀ _ hr.ne').ge) hp
  have he (i : I) : dist (f i) c ^ (-p) = u i ^ (-p) * r ^ (-p) := by
    rw [← Real.mul_rpow (div_nonneg dist_nonneg hr.le : 0 ≤ u i) hr.le,
      show u i * r = dist (f i) c from div_mul_cancel₀ _ hr.ne']
  simp_rw [he]
  rw [tsum_mul_right]
  exact ⟨hs.mul_right _, mul_le_mul_of_nonneg_right h (by positivity)⟩

section Cover

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Internal finite cover of an arbitrary subset of a ball, with the exact
volumetric cardinal bound. The centers form a maximum-cardinality separated
subset of the actual set being covered. -/
theorem exists_finset_isCover_card_le_of_subset_closedBall {s : Set E} {c : E} {R : ℝ} {ε : ℝ≥0}
    (hR : 0 ≤ R) (hε : 0 < ε) (hs : s ⊆ closedBall c R) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧
      Metric.IsSeparated (ε : ℝ≥0∞) (t : Set E) ∧ Metric.IsCover ε s (t : Set E) ∧
      (t.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ Module.finrank ℝ E := by
  have htb : TotallyBounded s := (isCompact_closedBall c R).totallyBounded.subset hs
  obtain ⟨t, hsub, hsep, hcover, _⟩ :=
    Metric.exists_finset_isSeparated_isCover hε.ne' htb
  exact ⟨t, hsub, hsep, hcover, finset_card_le_of_isSeparated_closedBall hR hε (hsub.trans hs) hsep⟩

/-- A real-radius interface to the internal cover theorem. Every center lies in
`s`, and every point of `s` is at distance at most `r` from a center. -/
theorem exists_finset_cover_card_le_of_subset_closedBall {s : Set E} {c : E} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hs : s ⊆ closedBall c R) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧
      (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) ∧
      (t.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  obtain ⟨t, hsub, _, hcover, hcard⟩ :=
    exists_finset_isCover_card_le_of_subset_closedBall (ε := ⟨r, hr.le⟩) hR (by exact hr) hs
  exact ⟨t, hsub, Metric.isCover_iff_forall_exists_dist.mp hcover, hcard⟩

/-- The canonical **internal** covering number is finite under the ball hypothesis.
This records the non-top hypothesis needed before reading its `toNat` value. -/
theorem coveringNumber_ne_top_of_subset_closedBall {s : Set E} {c : E} {R : ℝ}
    {ε : ℝ≥0} (hε : ε ≠ 0) (hs : s ⊆ closedBall c R) :
    Metric.coveringNumber ε s ≠ ⊤ := by
  have htb : TotallyBounded s := (isCompact_closedBall c R).totallyBounded.subset hs
  exact ne_top_of_le_ne_top (Metric.packingNumber_ne_top_of_totallyBounded hε htb)
    (Metric.coveringNumber_le_packingNumber ε s)

/-- Exact bound for the natural value of Mathlib's internal covering number.
The accompanying non-top result prevents interpreting `toNat ⊤ = 0` as a bound. -/
theorem coveringNumber_toNat_le_of_subset_closedBall {s : Set E} {c : E} {R : ℝ} {ε : ℝ≥0}
    (hR : 0 ≤ R) (hε : 0 < ε) (hs : s ⊆ closedBall c R) :
    ((Metric.coveringNumber ε s).toNat : ℝ) ≤
      (1 + 2 * R / (ε : ℝ)) ^ Module.finrank ℝ E := by
  obtain ⟨t, hsub, _, hcover, hcard⟩ := exists_finset_isCover_card_le_of_subset_closedBall hR hε hs
  have hle : Metric.coveringNumber ε s ≤ (t.card : ℕ∞) := by
    simpa using hcover.coveringNumber_le_encard hsub
  have hnat : (Metric.coveringNumber ε s).toNat ≤ t.card := by
    have hc := (ENat.natCast_toNat_le_self (Metric.coveringNumber ε s)).trans hle
    exact_mod_cast hc
  exact (Nat.cast_le.mpr hnat).trans hcard

/-- Dimension zero needs one center for a nonempty set and zero centers for an
empty set. It remains valid even at covering radius zero. -/
theorem exists_finset_cover_card_le_one_of_finrank_eq_zero (hE : Module.finrank ℝ E = 0)
    (s : Set E) (r : ℝ) (hr : 0 ≤ r) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧
      (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) ∧ t.card ≤ 1 := by
  classical
  have : Subsingleton E := Module.finrank_zero_iff.mp hE
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, by simp, by simp, by simp⟩
  · refine ⟨{a}, by simpa, ?_, by simp⟩
    intro x hx
    refine ⟨a, by simp, ?_⟩
    simpa [Subsingleton.elim x a] using hr

end Cover

end Metric
