/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.Analytic.MonomialFeatures
import ReasLib.Algebra.Polynomial.Taylor
import ReasLib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.Ring

/-!
# Monomial ratio coordinates for vertical expansions

Substituting a signed ratio times a common monomial scale for the ordinary
variable exposes a common power of the scale. The remaining expression is
analytic in features for the scale and the exponent differences, including
at zero scale.

On a zero-scale fiber the residual is a polynomial in the ratio. When the
penultimate coefficient vanishes and a lower coefficient at the least exponent
survives, its analytic order at every ratio center is strictly below its degree.
The complementary expansion factors out the ordinary power and bounds the
remaining lower terms by the size of a small signed ratio.
-/

public section

/-- The residual polynomial has analytic order below $k+1$ at every center when its
leading coefficient is nonzero, its lower terms have degrees below $k$, and some
lower term retains its nonzero coefficient because its residual factor is one. -/
lemma Real.analyticOrderAt_ratio_polynomial_lt {k j : ℕ} (degrees : Finset ℕ)
    (hDegrees : ∀ i ∈ degrees, i < k) (hj : j ∈ degrees) (lower residual : ℕ → ℝ)
    (hResidual : residual j = 1) (hLower : lower j ≠ 0) {leading : ℝ}
    (hLeading : leading ≠ 0) (center : ℝ) :
    analyticOrderAt
      (fun v : ℝ ↦ v ^ (k + 1) * leading +
        ∑ i ∈ degrees, v ^ i * residual i ^ (k + 1 - i) * lower i) center < (k + 1 : ℕ) := by
  classical
  let a (i : ℕ) := residual i ^ (k + 1 - i) * lower i
  let P := Polynomial.monomial (k + 1) leading + ∑ i ∈ degrees, Polynomial.monomial i (a i)
  -- At and above the penultimate index, no lower term contributes.
  have hCoeff (n : ℕ) (hn : k ≤ n) : P.coeff n = if k + 1 = n then leading else 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    have hSum : (∑ i ∈ degrees, if i = n then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (ne_of_lt ((hDegrees i hi).trans_le hn))
    rw [hSum, add_zero]
  have hDegree : P.natDegree = k + 1 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun n hn ↦ ?_
      rw [hCoeff n ((Nat.le_succ k).trans hn.le), ite_eq_right hn.ne]
    · rwa [hCoeff _ (Nat.le_succ k), ite_eq_left rfl]
  have hCentered : P.coeff k = 0 := by rw [hCoeff k le_rfl, ite_eq_right (Nat.succ_ne_self k)]
  have hJCoeff : P.coeff j = lower j := by
    simp only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      ite_eq_right (ne_of_gt ((hDegrees j hj).trans (Nat.lt_succ_self k))),
      zero_add]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp only [ite_true, a, hResidual, one_pow, one_mul]
    · exact fun i _ hij ↦ ite_eq_right hij
  -- Translate the polynomial, then bound the least nonzero coefficient by the survivor.
  obtain ⟨n, hn, hCoeffNonzero⟩ := Polynomial.exists_coeff_taylor_lt_natDegree_of_centered hDegree hCentered
    ⟨j, hDegree ▸ (hDegrees j hj).trans (Nat.lt_succ_self k), hJCoeff.symm ▸ hLower⟩ center
  have hTaylor : Polynomial.taylor center P ≠ 0 := by
    intro hZero
    exact hCoeffNonzero (hZero ▸ Polynomial.coeff_zero n)
  have hEval : (fun v : ℝ ↦ v ^ (k + 1) * leading +
        ∑ i ∈ degrees, v ^ i * residual i ^ (k + 1 - i) * lower i) = P.eval := by
    funext v
    simp only [P, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_monomial, a]
    ring_nf
  rw [hEval, Polynomial.analyticOrderAt_eval_eq_natTrailingDegree_taylor hTaylor]
  exact_mod_cast (Polynomial.natTrailingDegree_le_of_ne_zero hCoeffNonzero).trans_lt
    (hDegree ▸ hn)

/-- On a zero-scale monomial fiber, the ratio residual has analytic order below `k + 1`
at every center. Its lower degrees are below `k`, and both the leading coefficient
at zero and a lower coefficient attaining the least exponent are nonzero. -/
lemma Real.analyticOrderAt_zero_scale_ratio_lt {ι : Type*} [Fintype ι] {point least : ι → ℝ} {k j : ℕ}
    (degrees : Finset ℕ) (hDegrees : ∀ i ∈ degrees, i < k) (hj : j ∈ degrees)
    (exponent : ℕ → ι → ℝ) (hAttained : exponent j = least) (lower : ℕ → ℝ)
    (hLower : lower j ≠ 0) (leading : ℝ → ℝ) (hLeading : leading 0 ≠ 0)
    (hScale : (∏ l, point l ^ least l) = 0) (center : ℝ) :
    analyticOrderAt (fun v : ℝ ↦ v ^ (k + 1) * leading ((∏ l, point l ^ least l) * v) +
      ∑ i ∈ degrees, v ^ i * (∏ l, point l ^ (exponent i l - least l)) ^ (k + 1 - i) * lower i)
      center < (k + 1 : ℕ) := by
  -- At the minimizing index the residual exponent is zero even on the boundary.
  have hResidual : (∏ l, point l ^ (exponent j l - least l)) = 1 := by
    simp only [hAttained, sub_self, Real.rpow_zero, Finset.prod_const_one]
  simpa only [hScale, zero_mul] using Real.analyticOrderAt_ratio_polynomial_lt degrees hDegrees hj lower
    (fun i ↦ ∏ l, point l ^ (exponent i l - least l)) hResidual hLower hLeading center

namespace GeneralizedSemianalytic

/-- On a zero-scale fiber, the monomial ratio residual of leading degree
`k + 1` has finite analytic order strictly below `k + 1` after translating
any ratio center to the origin. The lower degrees are below `k`, the leading
coefficient at zero is nonzero, and a lower term attaining the least exponent
has nonzero coefficient. -/
lemma exists_analyticOrderAt_centered_ratio {ι : Type*} [Fintype ι] {point least : ι → ℝ} {k j : ℕ}
    (degrees : Finset ℕ) (hDegrees : ∀ i ∈ degrees, i < k) (hj : j ∈ degrees)
    (exponent : ℕ → ι → ℝ) (hAttained : exponent j = least) (lower : ℕ → ℝ)
    (hLower : lower j ≠ 0) (leading : ℝ → ℝ) (hLeading : leading 0 ≠ 0)
    (hScale : (∏ l, point l ^ least l) = 0) (center : ℝ) :
    let M := ∏ l, point l ^ least l
    let residual (v : ℝ) := v ^ (k + 1) * leading (M * v) +
      ∑ i ∈ degrees, v ^ i * (∏ l, point l ^ (exponent i l - least l)) ^ (k + 1 - i) * lower i
    ∃ order : ℕ, order < k + 1 ∧
      analyticOrderAt (fun t : ℝ ↦ residual (center + t)) 0 = (order : ℕ∞) := by
  intro M residual
  -- Translate the exact slice, not an independent monomial feature variable.
  let shift : ℝ → ℝ := fun t ↦ center + t
  have hShift : AnalyticAt ℝ shift 0 := analyticAt_const.add analyticAt_id
  have hShiftDeriv : HasDerivAt shift 1 0 := (hasDerivAt_id (0 : ℝ)).const_add center
  have hDeriv : deriv shift 0 ≠ 0 := by
    rw [hShiftDeriv.deriv]
    exact one_ne_zero
  have hOrder : analyticOrderAt (residual ∘ shift) 0 = analyticOrderAt residual center := by
    simpa only [shift, add_zero] using
      (analyticOrderAt_comp_of_deriv_ne_zero (f := residual) hShift hDeriv)
  have hBound : analyticOrderAt residual center < (k + 1 : ℕ) :=
    Real.analyticOrderAt_zero_scale_ratio_lt degrees hDegrees hj exponent hAttained lower hLower leading
      hLeading hScale center
  -- The strict bound rules out infinite order, so the natural order is exact.
  have hFinite : analyticOrderAt residual center ≠ ⊤ := ne_of_lt (hBound.trans_le le_top)
  have hCast : ((analyticOrderNatAt residual center : ℕ) : ℕ∞) =
      analyticOrderAt residual center := Nat.cast_analyticOrderNatAt hFinite
  refine ⟨analyticOrderNatAt residual center, ?_, hOrder.trans hCast.symm⟩
  exact_mod_cast hCast ▸ hBound

/-- Enlarge the base exponent family with the balancing exponent and, at each
retained degree, the difference between its exponent and the balancing exponent. -/
@[expose] def ratioFeatures {ι α : Type*} (degrees : Finset ℕ) (features : α → ι → ℝ)
    (least : ι → ℝ) (exponent : ℕ → ι → ℝ) : α ⊕ Option degrees → ι → ℝ :=
  Sum.elim features (fun i ↦ i.elim least fun j l ↦ exponent j l - least l)

/-- Recover the base feature tuple by projecting onto the original blocks of
monomial and ordinary coordinates. -/
@[expose] def ratioBase {α κ : Type*} {degrees : Finset ℕ}
    (z : ((α ⊕ Option degrees) → ℝ) × ((κ ⊕ Unit) → ℝ)) : (α → ℝ) × (κ → ℝ) :=
  (fun a ↦ z.1 (.inl a), fun b ↦ z.2 (.inl b))

/-- Evaluate the normalized residual in independent feature coordinates. The
signed ratio and appended monomials enter through projections and natural powers. -/
@[expose] noncomputable def ratioResidual {α κ : Type*} (degrees : Finset ℕ) (d : ℕ)
    (lower : ℕ → ((α → ℝ) × (κ → ℝ)) → ℝ)
    (leading : (((α → ℝ) × (κ → ℝ)) × ℝ) → ℝ)
    (z : ((α ⊕ Option degrees) → ℝ) × ((κ ⊕ Unit) → ℝ)) : ℝ :=
  let v := z.2 (.inr ())
  v ^ d * leading (ratioBase z, z.1 (.inr none) * v) +
    ∑ i : degrees, v ^ (i : ℕ) * z.1 (.inr (some i)) ^ (d - (i : ℕ)) * lower i (ratioBase z)

/-- The independent-coordinate ratio residual is analytic at a feature point if
the lower coefficients are analytic at its base and the leading coefficient is
analytic at its base and scaled ratio. -/
lemma analyticAt_ratioResidual {α κ : Type*} [Fintype α] [Fintype κ]
    (degrees : Finset ℕ) (d : ℕ) (lower : ℕ → ((α → ℝ) × (κ → ℝ)) → ℝ)
    (leading : (((α → ℝ) × (κ → ℝ)) × ℝ) → ℝ)
    (z : ((α ⊕ Option degrees) → ℝ) × ((κ ⊕ Unit) → ℝ))
    (hLower : ∀ i ∈ degrees, AnalyticAt ℝ (lower i) (ratioBase z))
    (hLeading : AnalyticAt ℝ leading (ratioBase z, z.1 (.inr none) * z.2 (.inr ()))) :
    AnalyticAt ℝ (ratioResidual degrees d lower leading) z := by
  -- All data entering a coefficient are analytic projections or their products.
  have first (a : α ⊕ Option degrees) : AnalyticAt ℝ (fun q : ((α ⊕ Option degrees) → ℝ) × ((κ ⊕ Unit) → ℝ) ↦ q.1 a) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ Option degrees ↦ ℝ) a).analyticAt
      z.1 |>.comp analyticAt_fst
  have second (b : κ ⊕ Unit) : AnalyticAt ℝ (fun q : ((α ⊕ Option degrees) → ℝ) × ((κ ⊕ Unit) → ℝ) ↦ q.2 b) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ Unit ↦ ℝ) b).analyticAt
      z.2 |>.comp analyticAt_snd
  have hBase : AnalyticAt ℝ ratioBase z :=
    (AnalyticAt.pi fun a ↦ first (.inl a)).prod (AnalyticAt.pi fun b ↦ second (.inl b))
  have hRatio := second (.inr ())
  have hArgument : AnalyticAt ℝ (fun q ↦ (ratioBase q, q.1 (.inr none) * q.2 (.inr ()))) z :=
    hBase.prod ((first (.inr none)).mul hRatio)
  have hFirst := (hRatio.pow d).mul (hLeading.comp_of_eq hArgument rfl)
  -- The finite sum uses only the retained coefficient indices.
  exact hFirst.add (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    ((hRatio.pow i.val).mul ((first (.inr (some i))).pow (d - i.val))).mul
      ((hLower i i.property).comp hBase))

/-- Evaluating the ratio residual on the enlarged monomial feature lift gives
the physical residual, with the balancing and difference monomials evaluated
on the generalized coordinates. -/
lemma ratioResidual_featureLift {ι α κ : Type*} [Fintype ι]
    (degrees : Finset ℕ) (d : ℕ) (features : α → ι → ℝ)
    (least : ι → ℝ) (exponent : ℕ → ι → ℝ)
    (lower : ℕ → ((α → ℝ) × (κ → ℝ)) → ℝ)
    (leading : (((α → ℝ) × (κ → ℝ)) × ℝ) → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) :
    ratioResidual degrees d lower leading
        (monomialFeatureLift (ratioFeatures degrees features least exponent) (x, Sum.elim y (fun _ ↦ v))) =
      v ^ d * leading (monomialFeatureLift features (x, y), (∏ l, x l ^ least l) * v) +
        ∑ i ∈ degrees, v ^ i * (∏ l, x l ^ (exponent i l - least l)) ^ (d - i) *
          lower i (monomialFeatureLift features (x, y)) := by
  -- Projection evaluation leaves only the conversion from subtype to finset sum.
  simpa only [ratioResidual, monomialFeatureLift, ratioFeatures, ratioBase,
    Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] using
    congrArg (v ^ d * leading (monomialFeatureLift features (x, y), (∏ l, x l ^ least l) * v) + ·)
      (Finset.sum_coe_sort degrees fun i ↦
        v ^ i * (∏ l, x l ^ (exponent i l - least l)) ^ (d - i) *
          lower i (monomialFeatureLift features (x, y)))

/-- When the retained degrees are at most `d` and the nonnegative balancing
exponent is a coordinatewise lower bound, the regular expansion on nonnegative
coordinates factors as the balancing monomial to power `d` times the lifted ratio
residual, including at zero scale. -/
lemma regularExpansion_factor_ratioLift {ι α κ : Type*} [Fintype ι] (degrees : Finset ℕ) (d : ℕ)
    (hDegrees : ∀ i ∈ degrees, i ≤ d) (features : α → ι → ℝ)
    (least : ι → ℝ) (hLeast : 0 ≤ least) (exponent : ℕ → ι → ℝ)
    (hExponents : ∀ i ∈ degrees, least ≤ exponent i)
    (lower : ℕ → ((α → ℝ) × (κ → ℝ)) → ℝ)
    (leading : (((α → ℝ) × (κ → ℝ)) × ℝ) → ℝ)
    {x : ι → ℝ} (hx : 0 ≤ x) (y : κ → ℝ) (v : ℝ) :
    let base := monomialFeatureLift features (x, y)
    let M := ∏ l, x l ^ least l
    (M * v) ^ d * leading (base, M * v) +
      ∑ i ∈ degrees, (M * v) ^ i * (∏ l, x l ^ exponent i l) ^ (d - i) * lower i base =
      M ^ d * ratioResidual degrees d lower leading
        (monomialFeatureLift (ratioFeatures degrees features least exponent) (x, Sum.elim y (fun _ ↦ v))) := by
  intro base M
  -- Evaluate on the common lift before factoring the regular expansion.
  rw [ratioResidual_featureLift]
  exact Real.regularExpansion_factor_monomial hx hLeast degrees hDegrees exponent hExponents
    (fun i ↦ lower i base) (fun t ↦ leading (base, t)) v

/-- The centered signed ratio line fixes all base coordinates at zero and
varies the last ordinary coordinate. -/
@[expose] def centeredRatioLine {ι₀ ιp κ : Type*} (t : ℝ) :
    (ι₀ → ℝ) × ((ιp ⊕ (κ ⊕ Unit)) → ℝ) :=
  (0, Sum.elim 0 (Sum.elim 0 (fun _ ↦ t)))

/-- At a zero balancing scale, analytic coefficients and a nonzero lower term
attaining the least exponent give an analytic residual on the recentered feature
lift. It agrees with the original residual throughout the positive-shift region
and has finite order below `k + 1` on the signed ratio slice at any center, when
the lower degrees are below `k` and the leading coefficient at zero is nonzero. -/
lemma exists_analytic_centered_ratioResidual {ι₀ ιp α κ : Type*}
    [Fintype ι₀] [Fintype ιp] [Fintype α] [Fintype κ]
    (positive : ιp → ℝ) (hPos : ∀ i, 0 < positive i) (ordinary : κ → ℝ) (center : ℝ)
    {k j : ℕ} (degrees : Finset ℕ) (hDegrees : ∀ i ∈ degrees, i < k) (hj : j ∈ degrees)
    (features : α → ι₀ ⊕ ιp → ℝ) (least : ι₀ ⊕ ιp → ℝ)
    (exponent : ℕ → (ι₀ ⊕ ιp) → ℝ) (hAttained : exponent j = least)
    (lower : ℕ → ((α → ℝ) × (κ → ℝ)) → ℝ)
    (leading : (((α → ℝ) × (κ → ℝ)) × ℝ) → ℝ)
    (hScale : (∏ l, Sum.elim (0 : ι₀ → ℝ) positive l ^ least l) = 0)
    (hLowerAt : ∀ i ∈ degrees,
      AnalyticAt ℝ (lower i) (monomialFeatureLift features (Sum.elim 0 positive, ordinary)))
    (hLeadingAt : AnalyticAt ℝ leading (monomialFeatureLift features (Sum.elim 0 positive, ordinary), 0))
    (hLower : lower j (monomialFeatureLift features (Sum.elim 0 positive, ordinary)) ≠ 0)
    (hLeading : leading (monomialFeatureLift features (Sum.elim 0 positive, ordinary), 0) ≠ 0) :
    let all := ratioFeatures degrees features least exponent
    let lift := monomialFeatureLift (fun a i ↦ all a (.inl i))
    let shift := mixedRecenter positive (Sum.elim ordinary (fun _ : Unit ↦ center))
    ∃ G : (((α ⊕ Option degrees) → ℝ) × ((ιp ⊕ (κ ⊕ Unit)) → ℝ)) → ℝ,
      AnalyticAt ℝ G (lift 0) ∧
      (∀ x, (∀ i, 0 < positive i + x.2 (.inl i)) →
        G (lift x) = ratioResidual degrees (k + 1) lower leading
          (monomialFeatureLift all (shift x))) ∧
      ∃ order : ℕ, order < k + 1 ∧ analyticOrderAt (fun t : ℝ ↦ G (lift (centeredRatioLine t))) 0 =
        (order : ℕ∞) := by
  intro all lift shift
  let point : ι₀ ⊕ ιp → ℝ := Sum.elim 0 positive
  let base := monomialFeatureLift features (point, ordinary)
  let M := ∏ l, point l ^ least l
  let old : κ ⊕ Unit → ℝ := Sum.elim ordinary (fun _ ↦ center)
  let F := ratioResidual degrees (k + 1) lower leading
  have hSlice (t : ℝ) : shift (centeredRatioLine t) = (point, Sum.elim ordinary (fun _ ↦ center + t)) := by
    -- The retained axes are zero and only the old ratio receives an increment.
    refine Prod.ext (funext fun l ↦ ?_) (funext fun b ↦ ?_)
    · cases l <;> simp only [shift, mixedRecenter, centeredRatioLine, point, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, add_zero]
    · cases b <;> simp only [shift, mixedRecenter, centeredRatioLine, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, add_zero]
  have hOrigin : shift 0 = (point, old) := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun b ↦ ?_)
    · cases l <;> simp only [shift, mixedRecenter, point, Prod.fst_zero, Prod.snd_zero,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
    · simp only [shift, mixedRecenter, old, Prod.snd_zero, Pi.zero_apply, add_zero]
  obtain ⟨liftBack, hBack⟩ := exists_analytic_recentered_featureLift positive old all
  have hPosAtZero : ∀ i, 0 < positive i + (0 : (ι₀ → ℝ) × (ιp ⊕ (κ ⊕ Unit) → ℝ)).2 (.inl i) :=
    fun i ↦ (add_zero (positive i)).symm ▸ hPos i
  obtain ⟨hBackAt, hBackEval⟩ := hBack 0 hPosAtZero
  -- Check analyticity at actual lifted centers, including any exponent-zero features.
  have hF : AnalyticAt ℝ F (monomialFeatureLift all (point, old)) := by
    refine analyticAt_ratioResidual _ _ _ _ _ hLowerAt ?_
    have hMv : M * center = 0 := (congrArg (· * center) hScale).trans (zero_mul _)
    change AnalyticAt ℝ leading (base, M * center)
    rwa [hMv]
  have hCenter : liftBack (lift 0) = monomialFeatureLift all (point, old) := hBackEval.trans (congrArg _ hOrigin)
  refine ⟨F ∘ liftBack, hF.comp_of_eq hBackAt hCenter, ?_, ?_⟩
  · -- Keep the same recentering map for evaluation and for later chart composition.
    intro x hx
    exact congrArg F (hBack x hx).2
  · obtain ⟨order, hSmall, hOrder⟩ := exists_analyticOrderAt_centered_ratio degrees hDegrees hj
      exponent hAttained (fun i ↦ lower i base) hLower (fun v ↦ leading (base, v)) hLeading hScale center
    refine ⟨order, hSmall, (analyticOrderAt_congr (Filter.Eventually.of_forall fun t ↦ ?_)).trans hOrder⟩
    -- Compare with the exact physical slice before transferring its order.
    have ht (i : ιp) : 0 < positive i + (centeredRatioLine (ι₀ := ι₀) (κ := κ) t).2 (.inl i) :=
      (add_zero (positive i)).symm ▸ hPos i
    calc
      (F ∘ liftBack) (lift (centeredRatioLine t)) =
          F (monomialFeatureLift all (shift (centeredRatioLine t))) :=
        congrArg F (hBack (centeredRatioLine t) ht).2
      _ = _ := (congrArg (fun x ↦ F (monomialFeatureLift all x)) (hSlice t)).trans
        (ratioResidual_featureLift degrees (k + 1) features least exponent lower leading point ordinary
          (center + t))

end GeneralizedSemianalytic

/-- When the absolute ratio is bounded by `bound ≤ 1` and the residual factors lie in
`[0, 1]`, the absolute tail is at most `bound` times the sum of absolute lower
coefficients. Each lower degree lies below `d` and supplies at least one ratio power. -/
lemma Real.abs_ratio_tail_le (degrees : Finset ℕ) {d : ℕ} (hDegrees : ∀ i ∈ degrees, i < d)
    {ratio bound : ℝ} (hRatio : |ratio| ≤ bound) (hBound : bound ≤ 1)
    (residual lower : ℕ → ℝ) (hResidual : ∀ i ∈ degrees, residual i ∈ Set.Icc 0 1) :
    |∑ i ∈ degrees, (ratio * residual i) ^ (d - i) * lower i| ≤
      bound * ∑ i ∈ degrees, |lower i| := by
  -- Bound each term separately, retaining just the first power of the ratio.
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (hResidual i hi).1]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hSmall : |ratio| * residual i ≤ bound :=
    (mul_le_mul_of_nonneg_left (hResidual i hi).2 (abs_nonneg _)).trans
      ((mul_one |ratio|).le.trans hRatio)
  have hNonneg : 0 ≤ |ratio| * residual i := mul_nonneg (abs_nonneg _) (hResidual i hi).1
  have hPred : d - i = (d - i - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt (hDegrees i hi))).symm
  rw [hPred, pow_succ]
  calc
    _ ≤ 1 * (|ratio| * residual i) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hNonneg (hSmall.trans hBound)) hNonneg
    _ ≤ bound := (one_mul _).le.trans hSmall

/-- When the scale is the ordinary value times the signed ratio and each lower degree
is at most `d`, the expansion factors by the ordinary value to the power `d`,
including when the ordinary value vanishes. -/
lemma Real.signed_ratio_expansion_eq (degrees : Finset ℕ) {d : ℕ}
    (hDegrees : ∀ i ∈ degrees, i ≤ d) {value scale ratio : ℝ}
    (hScale : scale = value * ratio) (residual lower : ℕ → ℝ) (leading : ℝ) :
    value ^ d * leading + ∑ i ∈ degrees, value ^ i * (scale * residual i) ^ (d - i) * lower i =
      value ^ d * (leading + ∑ i ∈ degrees, (ratio * residual i) ^ (d - i) * lower i) := by
  -- Distribute the common factor, then collect the ordinary powers termwise.
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hScale, mul_assoc, mul_pow]
  calc
    _ = (value ^ i * value ^ (d - i)) * ((ratio * residual i) ^ (d - i) * lower i) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hDegrees i hi)]
