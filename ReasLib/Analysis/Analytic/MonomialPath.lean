/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecialFunctions.PowerSeriesAsymptotics

/-!
# Leading powers of analytic germs along monomial paths

Along the path with coordinates `t ^ (-w i)` for positive weights `w i`,
a real analytic germ at the origin either vanishes for all sufficiently
large `t` or has a leading power. In the latter case, multiplying its
value along the path by a suitable real power of `t` gives a nonzero limit.

The proof expands the multilinear coefficients on coordinate unit vectors
and groups the absolutely convergent expansion by total weight. Positivity
of the weights makes each bounded range contain only finitely many
contributing coordinate tuples.
-/

public section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Real

/-- A multilinear coefficient evaluated on an ordered tuple
of coordinate unit vectors. -/
private noncomputable def coordinate_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (series : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (index : Σ n : ℕ, Fin n → ι) : ℝ :=
  series index.1 fun k ↦ Pi.single (index.2 k) 1

/-- The exponent contributed by a tuple of coordinate unit vectors. -/
private noncomputable def coordinate_weight {ι : Type*}
    (weights : ι → ℝ) (index : Σ n : ℕ, Fin n → ι) : ℝ :=
  ∑ k, weights (index.2 k)

/-- A positive lower bound on coordinate weights bounds the
length of each tuple of bounded weight. -/
private lemma finite_coordinate_tuples {ι : Type*} [Fintype ι] {weights : ι → ℝ} {floor : ℝ}
    (floorPositive : 0 < floor) (floorLE : ∀ i, floor ≤ weights i) (bound : ℝ) :
    {index | coordinate_weight weights index ≤ bound}.Finite := by
  -- Bound the length first and then use the finite set of tuples of each length.
  obtain ⟨length, hlength⟩ := exists_nat_gt (bound / floor)
  have lengthLE (index : {index | coordinate_weight weights index ≤ bound}) : index.val.1 < length := by
    have lower : (index.val.1 : ℝ) * floor ≤ coordinate_weight weights index.val := by
      simpa only [coordinate_weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin index.val.1))) (fun k _ ↦ floorLE (index.val.2 k))
    exact_mod_cast ((le_div_iff₀ floorPositive).mpr (lower.trans index.property)).trans_lt hlength
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun index ↦
    (⟨⟨index.val.1, lengthLE index⟩, index.val.2⟩ : Σ n : Fin length, Fin n.val → ι)) ?_)
  intro left right equal
  exact Subtype.ext (congrArg (fun tuple : Σ n : Fin length, Fin n.val → ι ↦
    (⟨tuple.1.val, tuple.2⟩ : Σ n : ℕ, Fin n → ι)) equal)

/-- Expanding each multilinear degree on coordinate unit
vectors evaluates it as a finite sum of weighted monomials. -/
private lemma diagonal_eq_coordinate_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (series : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (weights : ι → ℝ)
    {input : ℝ} (positive : 0 < input) (degree : ℕ) :
    (series degree fun _ ↦ fun i ↦ input ^ (-weights i)) =
      ∑ tuple : Fin degree → ι, coordinate_coeff series ⟨degree, tuple⟩ *
        input ^ (-coordinate_weight weights ⟨degree, tuple⟩) := by
  -- Expand multilinearly, then collect the product of scalars into one real power.
  let path (i : ι) : ℝ := input ^ (-weights i)
  let monomial (i : ι) : ι → ℝ := path i • Pi.single i 1
  have decompose : path = ∑ i, monomial i := pi_eq_sum_univ' path
  have expanded := (series degree).toMultilinearMap.map_sum (fun (_ : Fin degree) i ↦ monomial i)
  calc
    _ = series degree (fun _ ↦ ∑ i, monomial i) := congrArg (fun y ↦ series degree (fun _ ↦ y)) decompose
    _ = ∑ tuple : Fin degree → ι, series degree (fun k ↦ monomial (tuple k)) := expanded
    _ = _ := by
      refine Finset.sum_congr rfl fun tuple _ ↦ ?_
      have factors : ∏ k, path (tuple k) = input ^ (-coordinate_weight weights ⟨degree, tuple⟩) := by
        rw [coordinate_weight, ← Finset.sum_neg_distrib]
        exact (rpow_sum_of_pos positive _ Finset.univ).symm
      rw [(series degree).map_smul_univ (fun k ↦ path (tuple k)) (fun k ↦ Pi.single (tuple k) 1),
        factors, smul_eq_mul, mul_comm]
      rfl

/-- The tuple expansion converges absolutely at any base
where the cardinality times the largest coordinate monomial lies in the radius. -/
private lemma summable_coordinate_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (series : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (weights : ι → ℝ)
    {floor base : ℝ} (positive : 0 < base) (large : 1 ≤ base) (floorLE : ∀ i, floor ≤ weights i)
    {r : ℝ≥0} (small : (Fintype.card ι : ℝ) * base ^ (-floor) ≤ r)
    (inside : (r : ℝ≥0∞) < series.radius) :
    Summable fun index ↦ ‖coordinate_coeff series index * base ^ (-coordinate_weight weights index)‖ := by
  -- At each degree, the norm of one basis evaluation is bounded by the operator norm.
  let terms (index : Σ n : ℕ, Fin n → ι) :=
    ‖coordinate_coeff series index * base ^ (-coordinate_weight weights index)‖
  have bounded (degree : ℕ) (tuple : Fin degree → ι) :
      terms ⟨degree, tuple⟩ ≤ ‖series degree‖ * (base ^ (-floor)) ^ degree := by
    have normBound : ‖coordinate_coeff series ⟨degree, tuple⟩‖ ≤ ‖series degree‖ := by
      simpa only [coordinate_coeff, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
        (series degree).le_opNorm (fun k ↦ Pi.single (tuple k) 1)
    have floorSum : (degree : ℝ) * floor ≤ coordinate_weight weights ⟨degree, tuple⟩ := by
      simpa only [coordinate_weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin degree))) (fun k _ ↦ floorLE (tuple k))
    have expBound : base ^ (-coordinate_weight weights ⟨degree, tuple⟩) ≤ (base ^ (-floor)) ^ degree := by
      rw [← rpow_mul_natCast positive.le, neg_mul, mul_comm floor]
      exact rpow_le_rpow_of_exponent_le large (neg_le_neg floorSum)
    unfold terms
    rw [norm_mul, norm_of_nonneg (rpow_nonneg positive.le _)]
    exact mul_le_mul normBound expBound (rpow_nonneg positive.le _) (norm_nonneg _)
  -- Summing the per-tuple bound multiplies it by `card ι ^ degree`.
  have degreeBound (degree : ℕ) :
      (∑' tuple : Fin degree → ι, terms ⟨degree, tuple⟩) ≤ ‖series degree‖ * (r : ℝ) ^ degree := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin degree → ι, ‖series degree‖ * (base ^ (-floor)) ^ degree :=
        Finset.sum_le_sum fun tuple _ ↦ bounded degree tuple
      _ = ‖series degree‖ * ((Fintype.card ι : ℝ) * base ^ (-floor)) ^ degree := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small _) (norm_nonneg _)
  refine (summable_sigma_of_nonneg (f := terms) fun _ ↦ norm_nonneg _).2
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  exact (series.summable_norm_mul_pow inside).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) degreeBound

/-- On a path of finitely many decaying real monomials,
an analytic germ is either eventually zero or has a nonzero leading power asymptote. -/
lemma eventually_zero_or_leading_monomial_path {ι : Type*} [Fintype ι]
    {germ : (ι → ℝ) → ℝ} (analytic : AnalyticAt ℝ germ 0)
    (weights : ι → ℝ) (positive : ∀ i, 0 < weights i) :
    (∀ᶠ input : ℝ in atTop, germ (fun i ↦ input ^ (-weights i)) = 0) ∨
      ∃ leading value : ℝ, value ≠ 0 ∧ Tendsto
        (fun input : ℝ ↦ input ^ leading * germ (fun i ↦ input ^ (-weights i)))
        atTop (𝓝 value) := by
  classical
  -- The empty path is constant. Otherwise the finite coordinate weights have a positive minimum.
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · have constant (input : ℝ) : (fun i ↦ input ^ (-weights i)) = 0 := Subsingleton.elim ..
    by_cases value : germ 0 = 0
    · exact Or.inl (Eventually.of_forall fun input ↦ (congrArg germ (constant input)).trans value)
    · refine Or.inr ⟨0, germ 0, value, ?_⟩
      simpa only [rpow_zero, one_mul, constant] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ germ 0) atTop (𝓝 (germ 0)))
  obtain ⟨i, _, minWeight⟩ := Finset.exists_min_image Finset.univ weights Finset.univ_nonempty
  let floor := weights i
  have floorLE (j : ι) : floor ≤ weights j := minWeight j (Finset.mem_univ j)
  obtain ⟨series, hasSeries⟩ := analytic
  obtain ⟨r, rpos, inside⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hasSeries.radius_pos
  have rpos' : 0 < (r : ℝ) := by exact_mod_cast rpos
  have decays := (tendsto_rpow_neg_atTop (positive i)).const_mul (Fintype.card ι : ℝ)
  rw [mul_zero] at decays
  obtain ⟨base, baseLarge, baseSmall⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (decays.eventually_lt_const rpos')).exists
  have basePositive := zero_lt_one.trans_le baseLarge
  let weight := coordinate_weight weights
  let coeff := coordinate_coeff series
  have absolutely := summable_coordinate_expansion series weights basePositive baseLarge floorLE
    baseSmall.le inside
  have nonneg (index) : 0 ≤ weight index :=
    Finset.sum_nonneg fun k _ ↦ (positive (index.2 k)).le
  -- Evaluate the analytic expansion on the path and regroup the tuple expansion by degree.
  let path (input : ℝ) (i : ι) : ℝ := input ^ (-weights i)
  have toZero : Tendsto path atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_rpow_neg_atTop (positive i)
  have pathSum := toZero.eventually hasSeries.eventually_hasSum_sub
  have evaluate : ∀ᶠ input : ℝ in atTop,
      (∑' index, coeff index * input ^ (-weight index)) = germ (path input) := by
    filter_upwards [pathSum, eventually_ge_atTop base] with input sums large
    let terms (index : Σ n : ℕ, Fin n → ι) := coeff index * input ^ (-weight index)
    have summable : Summable terms :=
      (summable_norm_mul_rpow_neg_of_le nonneg basePositive large absolutely).of_norm
    have diagonal : (∑' degree : ℕ, series degree (fun _ ↦ path input)) = germ (path input) := by
      simpa only [sub_zero] using sums.tsum_eq
    calc
      _ = ∑' degree : ℕ, ∑' tuple : Fin degree → ι, terms ⟨degree, tuple⟩ :=
        summable.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
      _ = ∑' degree : ℕ, series degree (fun _ ↦ path input) := by
        refine tsum_congr fun degree ↦ ?_
        rw [tsum_fintype]
        exact (diagonal_eq_coordinate_sum series weights (basePositive.trans_le large) degree).symm
      _ = _ := diagonal
  rcases eventually_zero_or_leading_rpow_of_finite_sublevels weight coeff nonneg
      (finite_coordinate_tuples (positive i) floorLE) basePositive absolutely with zeroTail | leadingTail
  · exact Or.inl ((evaluate.and zeroTail).mono fun _ ⟨same, zero⟩ ↦ same.symm.trans zero)
  · obtain ⟨leading, value, nonzero, limits⟩ := leadingTail
    exact Or.inr ⟨leading, value, nonzero, limits.congr' <|
      evaluate.mono fun input h ↦ congrArg (fun y : ℝ ↦ input ^ leading * y) h⟩

end Real
