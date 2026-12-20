/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.NormalizedGaps
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A convex function without the Kurdyka–Łojasiewicz property

An everywhere finite convex function on the Euclidean plane can fail the
limiting-subdifferential Kurdyka–Łojasiewicz inequality at a global minimizer.
The construction takes a supremum of affine functions with prescribed
contacts on concentric circles. The contact values decrease to the minimum,
while their normalized gaps have divergent sum in every neighborhood of
a suitable cluster point. A desingularizer there would force that sum to
converge.
-/

open Filter Set
open scoped RealInnerProductSpace Topology BigOperators

namespace KurdykaLojasiewicz

section Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global affine support gives a limiting subgradient. -/
private lemma memLimitingOfAffineSupport {f : E → ℝ} {x v : E}
    (hs : ∀ y, f x + ⟪v, y - x⟫ ≤ f y) :
    v ∈ Subdifferential.limiting (fun y ↦ (f y : EReal)) x := by
  -- Constant points and Fréchet subgradients also have constant function values.
  refine Subdifferential.mem_limiting_iff.mpr
    ⟨fun _ ↦ x, fun _ ↦ v, fun _ ↦ ?_, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds⟩
  refine Subdifferential.mem_frechet_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_lt_top _, ?_⟩
  intro ε hε
  refine Eventually.of_forall fun y ↦ ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact (add_le_add_right (sub_le_self _ (mul_nonneg hε.le (norm_nonneg (y - x)))) _).trans (hs y)

end Support

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Slope weights that decay geometrically and
also decrease by a factor controlled by the current gap. -/
private noncomputable def contactWeight (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => contactWeight g n * min (1 / 2) (g n / 12)

/-- Positive bounded gaps yield positive slopes
and descending heights with the prescribed height decrements and geometric tail bounds. -/
private lemma existsContactScales {g : ℕ → ℝ} (hg : ∀ n, 0 < g n) (hgmax : ∀ n, g n ≤ 4) :
    ∃ a t : ℕ → ℝ, (∀ n, 0 < a n) ∧ (∀ n, a n ≤ 1) ∧ (∀ n, 0 < t n) ∧
      (∀ n, t n - t (n + 1) = a n * g n) ∧ (∀ n, t n ≤ 8 * a n) ∧
      (∀ n, 12 * a (n + 1) ≤ a n * g n) ∧ Tendsto t atTop (𝓝 0) := by
  -- The tail from any index has a geometric majorant scaled by its initial weight.
  let a := contactWeight g
  have hhalfpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalflt : (1 / 2 : ℝ) < 1 := by norm_num
  have htwelve : (0 : ℝ) < 12 := by norm_num
  have hfour : (0 : ℝ) ≤ 4 := by norm_num
  have ha (n : ℕ) : 0 < a n := by
    induction n with
    | zero => norm_num [a, contactWeight]
    | succ n ih =>
      simp only [a, contactWeight]
      exact mul_pos ih (lt_min hhalfpos (div_pos (hg n) htwelve))
  have hhalf (n : ℕ) : a (n + 1) ≤ a n * (1 / 2) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (ha n).le
  have hfast (n : ℕ) : 12 * a (n + 1) ≤ a n * g n := by
    have h : a (n + 1) ≤ a n * (g n / 12) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (ha n).le
    linarith
  have hgeom (n k : ℕ) : a (k + n) ≤ a n * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (hhalf (k + n)).trans (mul_le_mul_of_nonneg_right ih hhalfpos.le)
  have ha0 : a 0 = 1 := rfl
  have hab (n : ℕ) : a n ≤ (1 / 2 : ℝ) ^ n := by
    simpa only [add_zero, ha0, one_mul] using hgeom 0 n
  have hdecr (n k : ℕ) : a (k + n) * g (k + n) ≤ (4 * a n) * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ a (k + n) * 4 := mul_le_mul_of_nonneg_left (hgmax _) (ha _).le
      _ ≤ (a n * (1 / 2 : ℝ) ^ k) * 4 := mul_le_mul_of_nonneg_right (hgeom n k) hfour
      _ = _ := by ring
  have hsgeom := summable_geometric_of_lt_one hhalfpos.le hhalflt
  have hs (n : ℕ) : Summable (fun k ↦ a (k + n) * g (k + n)) :=
    (hsgeom.mul_left _).of_nonneg_of_le (fun _ ↦ mul_nonneg (ha _).le (hg _).le) (hdecr n)
  -- Tail sums turn each weighted gap into the difference of two consecutive heights.
  let t (n : ℕ) := ∑' k : ℕ, a (k + n) * g (k + n)
  have htstep (n : ℕ) : t n - t (n + 1) = a n * g n := by
    have hadd := (hs n).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, zero_add, Nat.add_right_comm] at hadd
    exact sub_eq_iff_eq_add.mpr hadd.symm
  have htpos (n : ℕ) : 0 < t n := by
    refine (mul_pos (ha n) (hg n)).trans_le ?_
    simpa only [zero_add] using
      (hs n).le_tsum 0 (fun k _ ↦ mul_nonneg (ha (k + n)).le (hg (k + n)).le)
  have htupper (n : ℕ) : t n ≤ 8 * a n := by
    refine ((hs n).tsum_le_tsum (hdecr n) (hsgeom.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hhalfpos.le hhalflt]
    norm_num
    linarith
  refine ⟨a, t, ha, fun n ↦ (hab n).trans ?_, htpos, htstep, htupper, hfast, ?_⟩
  · exact pow_le_one₀ hhalfpos.le hhalflt.le
  · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hhalfpos.le hhalflt
    have hupper : Tendsto (fun n : ℕ ↦ 8 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul 8
    have heightBound (n : ℕ) : t n ≤ 8 * (1 / 2 : ℝ) ^ n := by
      have heightFactor : (0 : ℝ) ≤ 8 := by norm_num
      exact (htupper n).trans (mul_le_mul_of_nonneg_left (hab n) heightFactor)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ (htpos n).le) heightBound

/-- The pointwise supremum of affine functions and zero
is convex when the candidates are bounded above at each point. -/
private lemma convexEnvelope {p v : ℕ → E} {t : ℕ → ℝ} {f : E → ℝ}
    (hf : ∀ x, f x = sSup (insert 0 (range fun n ↦ t n + ⟪v n, x - p n⟫)))
    (hb : ∀ x, BddAbove (insert 0 (range fun n ↦ t n + ⟪v n, x - p n⟫))) :
    ConvexOn ℝ univ f := by
  -- Bound each affine competitor at the convex combination by the combined envelopes.
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab ↦ ?_⟩
  rw [hf (a • x + b • y)]
  refine csSup_le (insert_nonempty _ _) ?_
  intro z hz
  have hzero (w : E) : 0 ≤ f w := (hf w).symm ▸ le_csSup (hb w) (mem_insert _ _)
  rcases mem_insert_iff.mp hz with rfl | ⟨n, rfl⟩
  · exact add_nonneg (mul_nonneg ha (hzero x)) (mul_nonneg hb' (hzero y))
  have hplane (w : E) : t n + ⟪v n, w - p n⟫ ≤ f w :=
    (hf w).symm ▸ le_csSup (hb w) (mem_insert_of_mem _ (mem_range_self n))
  have hlin : t n + ⟪v n, a • x + b • y - p n⟫ =
      a * (t n + ⟪v n, x - p n⟫) + b * (t n + ⟪v n, y - p n⟫) := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    linear_combination (⟪v n, p n⟫ - t n) * hab
  simpa only [hlin, smul_eq_mul] using
    add_le_add (mul_le_mul_of_nonneg_left (hplane x) ha) (mul_le_mul_of_nonneg_left (hplane y) hb')

/-- Ordered contacts with a uniformly bounded radius
and positive directional deficits are realized by a nonnegative convex affine envelope. -/
private lemma existsConvexEnvelopeOfContacts {p u : ℕ → E} {g : ℕ → ℝ}
    (hp : ∀ n, ‖p n‖ ≤ 2) (hu : ∀ n, ‖u n‖ = 1)
    (hg : ∀ n, 0 < g n) (hgmax : ∀ n, g n ≤ 4)
    (hcut : ∀ {n m}, n < m → ⟪u n, p m - p n⟫ ≤ -(2 * g n)) :
    ∃ (f : E → ℝ) (a t : ℕ → ℝ), ConvexOn ℝ univ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ n, 0 < a n) ∧ (∀ n, 0 < t n) ∧ (∀ n, f (p n) = t n) ∧
      (∀ n, t n - t (n + 1) = a n * g n) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ n x, f (p n) + ⟪a n • u n, x - p n⟫ ≤ f x := by
  obtain ⟨a, t, ha, hab, htpos, htstep, htupper, hfast, htlim⟩ := existsContactScales hg hgmax
  let L (n : ℕ) (x : E) := t n + ⟪a n • u n, x - p n⟫
  let f (x : E) : ℝ := sSup (insert 0 (range fun n ↦ L n x))
  have hant : Antitone t := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((htstep n).symm ▸ mul_nonneg (ha n).le (hg n).le)
  have hupper (n : ℕ) (x : E) : L n x ≤ t n + a n * (‖x‖ + 2) := by
    have hinner := real_inner_le_norm (u n) (x - p n)
    rw [hu, one_mul] at hinner
    have hsub : ‖x - p n‖ ≤ ‖x‖ + 2 := (norm_sub_le _ _).trans (add_le_add_right (hp n) _)
    dsimp only [L]
    rw [real_inner_smul_left]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hinner.trans hsub) (ha n).le) _
  -- Uniform bounds give a finite supremum and each competitor lies below it.
  have hb (x : E) : BddAbove (insert 0 (range fun n ↦ L n x)) := by
    have hnorm : 0 ≤ ‖x‖ + 2 := by positivity
    refine ⟨t 0 + (‖x‖ + 2), ?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨n, rfl⟩
    · exact add_nonneg (htpos 0).le hnorm
    · refine (hupper n x).trans (add_le_add (hant (Nat.zero_le n)) ?_)
      exact mul_le_of_le_one_left hnorm (hab n)
  have hf0 (x : E) : 0 ≤ f x := le_csSup (hb x) (mem_insert _ _)
  have hsupport (n : ℕ) (x : E) : L n x ≤ f x :=
    le_csSup (hb x) (mem_insert_of_mem _ (mem_range_self n))
  have hself (n : ℕ) : L n (p n) = t n := by simp only [L, sub_self, inner_zero_right, add_zero]
  have hcontact (n : ℕ) : f (p n) = t n := by
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) ((hself n).symm ▸ hsupport n (p n))
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨m, rfl⟩
    · exact (htpos n).le
    -- Older planes are nonpositive at this contact. Newer planes are too shallow to dominate.
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hgap := mul_le_mul_of_nonneg_left (hcut hmn) (ha m).le
      have htail : t (m + 1) ≤ a m * g m := by
        linarith only [htupper (m + 1), ha (m + 1), hfast m]
      dsimp only [L]
      rw [real_inner_smul_left]
      linarith [htstep m, htpos n]
    · exact (hself m).le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hnm)
      have hheight : L (k + 1) (p n) ≤ t k := by
        calc
          _ ≤ t (k + 1) + a (k + 1) * (‖p n‖ + 2) := hupper _ _
          _ ≤ t (k + 1) + a (k + 1) * 4 := by
            have hnorm : ‖p n‖ + 2 ≤ 4 := by linarith only [hp n]
            exact add_le_add_right (mul_le_mul_of_nonneg_left hnorm (ha (k + 1)).le) _
          _ ≤ t k := by linarith only [htupper (k + 1), hfast k, htstep k, htpos (k + 1)]
      exact hheight.trans (hant (Nat.le_of_lt_succ hnm))
  refine ⟨f, a, t, convexEnvelope (fun _ ↦ rfl) hb, hf0, ha, htpos, hcontact, htstep, htlim, ?_⟩
  intro n x
  rw [hcontact n]
  exact hsupport n x

end Envelope

section Plane

/-- Rational parametrization of unit directions in the plane. -/
private noncomputable def planeDirection (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)]

/-- The inner-product deficit of two rational directions
is proportional to the squared distance between their parameters. -/
private lemma planeDirectionDeficit (s t : ℝ) :
    1 - ⟪planeDirection s, planeDirection t⟫ = 2 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
  -- Expand the two orthogonal coordinates and clear their positive denominators.
  simp only [planeDirection, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.inner_apply]
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

/-- Every rational direction has norm one. -/
private lemma normPlaneDirection (s : ℝ) : ‖planeDirection s‖ = 1 := by
  -- The self-deficit vanishes, so the squared norm is one.
  have h := planeDirectionDeficit s s
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_div,
    real_inner_self_eq_norm_sq, sub_eq_zero] at h
  nlinarith [norm_nonneg (planeDirection s)]

/-- On `[0,1]`, separation by at least `1 / (2*d)`
gives an inner-product deficit of at least `1 / (8*d^2)`. -/
private lemma planeDirectionSeparated {s t d : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : 0 < d) (hsep : 1 / (2 * d) ≤ t - s) :
    1 / (8 * d ^ 2) ≤ 1 - ⟪planeDirection s, planeDirection t⟫ := by
  -- The denominators are bounded by four while the numerator retains the separation.
  have hs' : 1 + s ^ 2 ≤ 2 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have ht' : 1 + t ^ 2 ≤ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have ht₀ : 0 ≤ 1 + t ^ 2 := by positivity
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hden : (1 + s ^ 2) * (1 + t ^ 2) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul hs' ht' ht₀ htwo
      _ = _ := by norm_num
  have hsep₀ : 0 ≤ 1 / (2 * d) := by positivity
  have hsq : (1 / (2 * d)) ^ 2 ≤ (t - s) ^ 2 := pow_le_pow_left₀ hsep₀ hsep _
  rw [planeDirectionDeficit, ← neg_sub t s, neg_sq]
  calc
    1 / (8 * d ^ 2) = 2 * (1 / (2 * d)) ^ 2 / 4 := by
      field_simp
      ring
    _ ≤ 2 * (t - s) ^ 2 / 4 := by gcongr
    _ ≤ _ := by
      refine div_le_div_of_nonneg_left ?_ ?_ hden
      · positivity
      · positivity

/-- The block with index `n.sqrt` has radius
`1 + 1 / (n.sqrt + 1)`. -/
private noncomputable def planeRadius (n : ℕ) : ℝ := 1 + 1 / ((n.sqrt : ℝ) + 1)

/-- The angular parameter runs through a rational grid
between the consecutive square indices that delimit a block. -/
private noncomputable def planeParameter (n : ℕ) : ℝ :=
  ((n - n.sqrt * n.sqrt : ℕ) : ℝ) / (2 * ((n.sqrt : ℝ) + 1))

/-- The gaps decrease as the inverse square of the block index. -/
private noncomputable def planeGap (n : ℕ) : ℝ := 1 / (16 * ((n.sqrt : ℝ) + 1) ^ 2)

/-- The planar sample at index `n` is on its block circle. -/
private noncomputable def planeContact (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  planeRadius n • planeDirection (planeParameter n)

/-- Block radii lie between one and two. -/
private lemma planeRadiusBounds (n : ℕ) : planeRadius n ∈ Icc (1 : ℝ) 2 := by
  -- The reciprocal of the positive block size lies in `[0,1]`.
  unfold planeRadius
  have h : 1 ≤ (n.sqrt : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n.sqrt)
  have hd : 0 < (n.sqrt : ℝ) + 1 := zero_lt_one.trans_le h
  have h' : 1 / ((n.sqrt : ℝ) + 1) ≤ 1 := (div_le_one hd).mpr h
  refine ⟨le_add_of_nonneg_right (one_div_pos.mpr hd).le, ?_⟩
  linarith only [h']

/-- The square-root block index keeps each grid
parameter in `[0,1]`. -/
private lemma planeParameterBounds (n : ℕ) : planeParameter n ∈ Icc (0 : ℝ) 1 := by
  -- Between successive squares the integer offset is at most twice the square root.
  have hnat : n - n.sqrt * n.sqrt ≤ n.sqrt + n.sqrt := by
    have h := Nat.sqrt_le_add n
    omega
  have hcast : ((n - n.sqrt * n.sqrt : ℕ) : ℝ) ≤ (n.sqrt : ℝ) + (n.sqrt : ℝ) := by
    exact_mod_cast hnat
  have hden : 0 < 2 * ((n.sqrt : ℝ) + 1) := by positivity
  unfold planeParameter
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  linarith

/-- Later grid points in one block advance by at least one step. -/
private lemma planeParameterSeparation {n m : ℕ} (hnm : n < m) (heq : n.sqrt = m.sqrt) :
    1 / (2 * ((n.sqrt : ℝ) + 1)) ≤ planeParameter m - planeParameter n := by
  -- Translate the strict index inequality to the integer offsets from the same square.
  have hn := Nat.sqrt_le n
  have hsub : (n - n.sqrt * n.sqrt) + 1 ≤ m - n.sqrt * n.sqrt := by omega
  have hc : ((n - n.sqrt * n.sqrt : ℕ) : ℝ) + 1 ≤ ((m - n.sqrt * n.sqrt : ℕ) : ℝ) := by
    exact_mod_cast hsub
  rw [planeParameter, planeParameter, ← heq, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ ?_
  · linarith only [hc]
  · positivity

/-- The radial decrease to any later square-root block
is at least twice the gap of the current block. -/
private lemma planeRadiusSeparation {n m : ℕ} (h : n.sqrt < m.sqrt) :
    1 / (8 * ((n.sqrt : ℝ) + 1) ^ 2) ≤ planeRadius n - planeRadius m := by
  -- The next block already moves inward by `1 / (d*(d+1))`, where `d = n.sqrt+1`.
  let d : ℝ := (n.sqrt : ℝ) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg n.sqrt)
  have hnat : n.sqrt + 1 ≤ m.sqrt := h
  have hcast : (n.sqrt : ℝ) + 1 ≤ (m.sqrt : ℝ) := by exact_mod_cast hnat
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hsucc : 0 < d + 1 := by positivity
  have hrec := one_div_le_one_div_of_le hsucc (add_le_add_left hcast 1)
  have hden : d * (d + 1) ≤ 8 * d ^ 2 := by
    nlinarith [mul_nonneg hdpos.le (sub_nonneg.mpr hd)]
  have hsame : 1 / (d * (d + 1)) = 1 / d - 1 / (d + 1) := by
    field_simp
    ring
  calc
    _ ≤ 1 / (d * (d + 1)) := one_div_le_one_div_of_le (mul_pos hdpos hsucc) hden
    _ = 1 / d - 1 / (d + 1) := hsame
    _ ≤ planeRadius n - planeRadius m := by
      dsimp only [planeRadius]
      dsimp only [d] at hrec ⊢
      linarith

/-- Every later contact lies strictly below the
support at the earlier contact, by at least two prescribed gaps. -/
private lemma planeContactCut {n m : ℕ} (hnm : n < m) :
    ⟪planeDirection (planeParameter n), planeContact m - planeContact n⟫ ≤ -(2 * planeGap n) := by
  -- Within a block use angular separation; across blocks use the radial decrease.
  let u (k : ℕ) := planeDirection (planeParameter k)
  have hu (k : ℕ) : ‖u k‖ = 1 := normPlaneDirection _
  have hself : ⟪u n, u n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hcontact (k : ℕ) : planeContact k = planeRadius k • u k := rfl
  have hplane : ⟪u n, planeContact m - planeContact n⟫ =
      planeRadius m * ⟪u n, u m⟫ - planeRadius n := by
    rw [hcontact m, hcontact n, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hself, mul_one]
  have hgap : 2 * planeGap n = 1 / (8 * ((n.sqrt : ℝ) + 1) ^ 2) := by
    unfold planeGap
    have hd : 0 < (n.sqrt : ℝ) + 1 := by positivity
    field_simp
    ring
  rw [hplane, hgap]
  rcases (Nat.sqrt_le_sqrt hnm.le).eq_or_lt with heq | hlt
  · have hd : 0 < (n.sqrt : ℝ) + 1 := by positivity
    have hdrop : 1 / (8 * ((n.sqrt : ℝ) + 1) ^ 2) ≤ 1 - ⟪u n, u m⟫ :=
      planeDirectionSeparated (planeParameterBounds n) (planeParameterBounds m)
        hd (planeParameterSeparation hnm heq)
    have hr : planeRadius m = planeRadius n := by simp only [planeRadius, heq]
    have hR : 1 ≤ planeRadius n := (planeRadiusBounds n).1
    have hscaled := mul_le_mul_of_nonneg_left hdrop (zero_le_one.trans hR)
    have hlower : 1 / (8 * ((n.sqrt : ℝ) + 1) ^ 2) ≤
        planeRadius n * (1 / (8 * ((n.sqrt : ℝ) + 1) ^ 2)) := by
      refine le_mul_of_one_le_left ?_ hR
      positivity
    rw [hr]
    nlinarith only [hscaled, hlower]
  · have hinner : ⟪u n, u m⟫ ≤ 1 := real_inner_le_one_of_norm_eq_one (hu n) (hu m)
    have hr : 1 ≤ planeRadius m := (planeRadiusBounds m).1
    have hmul := mul_le_mul_of_nonneg_left hinner (zero_le_one.trans hr)
    linarith [planeRadiusSeparation hlt]

/-- The planar gaps dominate a positive multiple
of the harmonic sequence. -/
private lemma notSummablePlaneGap : ¬ Summable planeGap := by
  -- The square of the block index is no larger than the contact index.
  intro h
  have hmajor (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 32 * planeGap n := by
    have hsq : (n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
    have hden : ((n.sqrt : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) := by
      nlinarith [sq_nonneg ((n.sqrt : ℝ) - 1)]
    calc
      _ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        field_simp
      _ ≤ 2 * (1 / ((n.sqrt : ℝ) + 1) ^ 2) := by
        gcongr
      _ = 32 * planeGap n := by
        unfold planeGap
        have hn : 0 < (n.sqrt : ℝ) + 1 := by positivity
        field_simp
        ring
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    refine (h.mul_left 32).of_nonneg_of_le (fun n ↦ ?_) hmajor
    positivity
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hsum

/-- The radii bound the norms of all planar contacts. -/
private lemma planeContactNorm (n : ℕ) : ‖planeContact n‖ ≤ 2 := by
  -- Scaling the unit direction gives exactly the positive block radius.
  have hr := planeRadiusBounds n
  simpa only [planeContact, norm_smul, Real.norm_eq_abs, normPlaneDirection, mul_one,
    abs_of_nonneg (zero_le_one.trans hr.1)] using hr.2

/-- Each prescribed planar gap is strictly positive and bounded. -/
private lemma planeGapBounds (n : ℕ) : planeGap n ∈ Ioc (0 : ℝ) 4 := by
  -- The gap denominator is positive and at least sixteen.
  unfold planeGap
  have h : 1 ≤ (n.sqrt : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n.sqrt)
  have hden : 0 < 16 * ((n.sqrt : ℝ) + 1) ^ 2 := by positivity
  refine ⟨one_div_pos.mpr hden, (div_le_iff₀ hden).mpr ?_⟩
  nlinarith [sq_nonneg ((n.sqrt : ℝ) + 1 - 1)]

end Plane

/-- Nonsummable nonnegative weights on a compact set
remain nonsummable in every neighborhood of some point of that set. -/
private lemma existsLocallyDivergent {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : ℕ → X} (hp : ∀ n, p n ∈ K)
    {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hdiv : ¬ Summable g) :
    ∃ x ∈ K, ∀ U ∈ 𝓝 x, ¬ Summable ((p ⁻¹' U).indicator g) := by
  classical
  -- If every point had a summable neighborhood, a finite subcover would bound the whole series.
  by_contra! h
  choose U hU hsum using h
  obtain ⟨A, hA⟩ := hK.elim_nhds_subcover' U hU
  have hs : Summable (fun n ↦ ∑ x ∈ A, ((p ⁻¹' U x x.property).indicator g) n) := by
    clear hA
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
    | @insert x A hx ih =>
      simpa only [Finset.sum_insert hx] using (hsum x x.property).add ih
  refine hdiv (hs.of_nonneg_of_le hg fun n ↦ ?_)
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hA (hp n))
  have hle := Finset.single_le_sum
    (f := fun x : K ↦ ((p ⁻¹' U x x.property).indicator g) n)
    (fun y _ ↦ indicator_nonneg (fun i _ ↦ hg i) n) hx
  rwa [indicator_of_mem (mem_preimage.mpr hpx)] at hle

/-- At a point of local divergence, a continuous
objective takes the limiting value of its contact sequence. -/
private lemma contactLimitValue {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {p : ℕ → X} {x : X} {g t : ℕ → ℝ}
    (hf : ContinuousAt f x) (hcontact : ∀ n, f (p n) = t n)
    (hlim : Tendsto t atTop (𝓝 0)) (hzero : 0 ≤ f x)
    (hdiv : ∀ U ∈ 𝓝 x, ¬ Summable ((p ⁻¹' U).indicator g)) : f x = 0 := by
  -- A positive value would give a neighborhood missing all contacts beyond a finite prefix.
  refine le_antisymm ?_ hzero
  by_contra! hpos
  have hhalf : f x / 2 < f x := by linarith
  have hhalfpos : 0 < f x / 2 := by positivity
  let U := f ⁻¹' Ioi (f x / 2)
  have hU : U ∈ 𝓝 x := hf (lt_mem_nhds hhalf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hhalfpos))
  refine hdiv U hU (summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_)
  have hnot : n ∉ p ⁻¹' U := by
    intro hmem
    have hlt : f x / 2 < f (p n) := hmem
    rw [hcontact n] at hlt
    exact (hN n (Nat.le_of_not_lt fun hlt ↦ hn (Finset.mem_range.mpr hlt))).not_gt hlt
  exact indicator_of_notMem hnot g

/-- An everywhere finite convex function on the Euclidean plane can have a global
minimizer at which its extended-real lift admits no Kurdyka–Łojasiewicz desingularizer
with respect to the limiting subdifferential. -/
public theorem exists_convex_not_kl_at_minimizer :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ConvexOn ℝ Set.univ f ∧
      ∃ x₀, IsMinOn f Set.univ x₀ ∧
        ¬ (∃ φ : ℝ → ℝ, KurdykaLojasiewicz.AtWith (fun x ↦ (f x : EReal)) x₀ φ) := by
  -- Realize the ordered planar cuts as exact contacts of a finite convex objective.
  let u (n : ℕ) := planeDirection (planeParameter n)
  have hu (n : ℕ) : ‖u n‖ = 1 := normPlaneDirection _
  have hg (n : ℕ) : 0 < planeGap n := (planeGapBounds n).1
  obtain ⟨f, a, t, hconv, hf0, ha, htpos, hcontact, hstep, htlim, hsupp⟩ :=
    existsConvexEnvelopeOfContacts planeContactNorm hu hg (fun n ↦ (planeGapBounds n).2)
      (fun h ↦ planeContactCut h)
  -- Compactness localizes the divergent gaps at a point of minimum, since contact heights vanish.
  have hp (n : ℕ) : planeContact n ∈ Metric.closedBall 0 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using planeContactNorm n
  obtain ⟨x₀, -, hdiv⟩ := existsLocallyDivergent (isCompact_closedBall 0 2) hp
    (fun n ↦ (hg n).le) notSummablePlaneGap
  have hfcont := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hx₀ := contactLimitValue hfcont.continuousAt hcontact htlim (hf0 x₀) hdiv
  refine ⟨f, hconv, x₀, isMinOn_iff.mpr (fun x _ ↦ hx₀.symm ▸ hf0 x), ?_⟩
  -- A desingularizer would make the very same local gap series summable.
  rintro ⟨φ, hφ⟩
  have hlevel (n : ℕ) : t n = f (planeContact n) - f x₀ := by
    rw [hcontact n, hx₀, sub_zero]
  have hdesc (n : ℕ) : t (n + 1) < t n :=
    sub_pos.mp ((hstep n).symm ▸ mul_pos (ha n) (hg n))
  have hnorm (n : ℕ) : ‖a n • u n‖ ≤ a n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha n), hu, mul_one]
  obtain ⟨U, hU, hsum⟩ := hφ.exists_summable_normalized_gaps hlevel htpos hdesc htlim ha
    (fun n ↦ memLimitingOfAffineSupport (hsupp n)) hnorm
  have hgap : (fun n ↦ (t n - t (n + 1)) / a n) = planeGap := by
    funext n
    rw [hstep, mul_div_cancel_left₀ _ (ha n).ne']
  exact hdiv U hU (hgap ▸ hsum)

end KurdykaLojasiewicz
