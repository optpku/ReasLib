/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A domain counterexample for convex inequality multipliers

On the real line, take the negative square root on the nonnegative ray
with value `+∞` elsewhere, together with the identity function. Both are
convex and there is no point where both are strictly negative. Yet only
the zero pair of nonnegative multipliers makes their weighted sum
nonnegative everywhere. The negative square root extension fails the
relative-interior domain condition for the multiplier alternative.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 21.
-/

public section

namespace ConvexInequality

/-- The negative square root extended by positive infinity:
`f₁(x) = -sqrt(x)` for `x ≥ 0` and `f₁(x) = +∞` for `x < 0`. -/
@[expose] noncomputable def negSqrtOnNonneg (x : ℝ) : EReal :=
  if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else (⊤ : EReal)

/-- The identity on the reals, with values coerced to `EReal`. -/
@[expose] def realIdentity (x : ℝ) : EReal :=
  (x : EReal)

/-- The epigraph of `x ↦ negSqrtOnNonneg x` is convex. -/
private lemma convexFunction_negSqrtOnNonneg :
    ConvexFunction (fun p : Fin 1 → ℝ => negSqrtOnNonneg (p 0)) := by
  -- Reduce the `EReal` epigraph constraint to a real inequality on `-sqrt` over `Ici 0`.
  rw [ConvexFunction, ConvexFunctionOn, epigraph_univ_eq_realEpigraph]
  change Convex ℝ {p : (Fin 1 → ℝ) × ℝ | negSqrtOnNonneg (p.1 0) ≤ (p.2 : EReal)}
  have hconvSqrt : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => -Real.sqrt x) := by
    exact Real.strictConcaveOn_sqrt.concaveOn.neg
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x.1 0 := by
    by_contra hx0neg
    have hxlt : x.1 0 < 0 := lt_of_not_ge hx0neg
    have : False := by
      simpa [negSqrtOnNonneg, hxlt.not_ge] using hx
    exact this
  have hy0 : 0 ≤ y.1 0 := by
    by_contra hy0neg
    have hylt : y.1 0 < 0 := lt_of_not_ge hy0neg
    have : False := by
      simpa [negSqrtOnNonneg, hylt.not_ge] using hy
    exact this
  have hxt : -Real.sqrt (x.1 0) ≤ x.2 := by
    have hxE : (((-Real.sqrt (x.1 0) : ℝ) : EReal) ≤ (x.2 : EReal)) := by
      simpa [negSqrtOnNonneg, hx0] using hx
    exact (EReal.coe_le_coe_iff).1 hxE
  have hyt : -Real.sqrt (y.1 0) ≤ y.2 := by
    have hyE : (((-Real.sqrt (y.1 0) : ℝ) : EReal) ≤ (y.2 : EReal)) := by
      simpa [negSqrtOnNonneg, hy0] using hy
    exact (EReal.coe_le_coe_iff).1 hyE
  have hcoord0 : ((a • x + b • y).1 0) = a * x.1 0 + b * y.1 0 := by
    simp [smul_eq_mul]
  have hz0' : 0 ≤ a * x.1 0 + b * y.1 0 := by
    nlinarith
  -- Apply Jensen's inequality for the convex function `-sqrt` on nonnegative inputs.
  have hsqrt0 :
      -Real.sqrt (a * x.1 0 + b * y.1 0)
        ≤ a * (-Real.sqrt (x.1 0)) + b * (-Real.sqrt (y.1 0)) := by
    have hsqrt' := hconvSqrt.2 hx0 hy0 ha hb hab
    simpa [smul_eq_mul] using hsqrt'
  have hweighted :
      a * (-Real.sqrt (x.1 0)) + b * (-Real.sqrt (y.1 0)) ≤ a * x.2 + b * y.2 := by
    have hax : a * (-Real.sqrt (x.1 0)) ≤ a * x.2 := by
      exact mul_le_mul_of_nonneg_left hxt ha
    have hby : b * (-Real.sqrt (y.1 0)) ≤ b * y.2 := by
      exact mul_le_mul_of_nonneg_left hyt hb
    linarith
  have hzE :
      (((-Real.sqrt (a * x.1 0 + b * y.1 0) : ℝ) : EReal) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)) :=
    (EReal.coe_le_coe_iff).2 (le_trans hsqrt0 hweighted)
  simpa [negSqrtOnNonneg, hcoord0, hz0', smul_eq_mul] using hzE

/-- The epigraph of `x ↦ realIdentity x = x` is convex. -/
private lemma convexFunction_realIdentity :
    ConvexFunction (fun p : Fin 1 → ℝ => realIdentity (p 0)) := by
  -- The defining inequality is linear in the `ℝ × ℝ` coordinates.
  rw [ConvexFunction, ConvexFunctionOn, epigraph_univ_eq_realEpigraph]
  change Convex ℝ {p : (Fin 1 → ℝ) × ℝ | ((p.1 0 : ℝ) : EReal) ≤ (p.2 : EReal)}
  intro x hx y hy a b ha hb hab
  have hxR : x.1 0 ≤ x.2 := (EReal.coe_le_coe_iff).1 hx
  have hyR : y.1 0 ≤ y.2 := (EReal.coe_le_coe_iff).1 hy
  have hax : a * x.1 0 ≤ a * x.2 := mul_le_mul_of_nonneg_left hxR ha
  have hby : b * y.1 0 ≤ b * y.2 := mul_le_mul_of_nonneg_left hyR hb
  have hsum : a * x.1 0 + b * y.1 0 ≤ a * x.2 + b * y.2 := by
    linarith
  simpa [realIdentity, smul_eq_mul] using hsum

/-- A global nonnegativity inequality with nonnegative multipliers
forces `lam1 = 0`. -/
private lemma firstMultiplier_eq_zero
    (lam1 lam2 : ℝ)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hglobal : ∀ x : ℝ,
      (0 : EReal) ≤ ((lam1 : EReal) * negSqrtOnNonneg x + (lam2 : EReal) * realIdentity x)) :
    lam1 = 0 := by
  -- Evaluate the global inequality at a test point tuned to `lam1` and `lam2`.
  by_contra hlam1ne
  have hlam1pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm hlam1ne)
  let r : ℝ := lam1 / (lam2 + 1)
  let x0 : ℝ := r ^ 2
  have hx0 : 0 ≤ x0 := by
    dsimp [x0]
    positivity
  have hlam2Plus1_pos : 0 < lam2 + 1 := by
    linarith
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hlam1 (le_of_lt hlam2Plus1_pos)
  have hsqrt_x0 : Real.sqrt x0 = r := by
    calc
      Real.sqrt x0 = Real.sqrt (r ^ 2) := by rfl
      _ = |r| := Real.sqrt_sq_eq_abs r
      _ = r := abs_of_nonneg hr_nonneg
  have hAtx0 := hglobal x0
  have hAtx0Real : 0 ≤ lam1 * (-Real.sqrt x0) + lam2 * x0 := by
    have hAtx0EReal :
        ((0 : ℝ) : EReal) ≤
          ((lam1 * (-Real.sqrt x0) + lam2 * x0 : ℝ) : EReal) := by
      simpa [negSqrtOnNonneg, realIdentity, hx0, EReal.coe_mul, EReal.coe_add,
        mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hAtx0
    exact (EReal.coe_le_coe_iff).1 hAtx0EReal
  -- Compute the test-point expression explicitly; it is strictly negative if `lam1 > 0`.
  have hExpr : lam1 * (-Real.sqrt x0) + lam2 * x0 = -(lam1 ^ 2 / (lam2 + 1) ^ 2) := by
    rw [hsqrt_x0]
    dsimp [x0, r]
    have hden_ne : lam2 + 1 ≠ 0 := by
      linarith
    field_simp [hden_ne]
    ring
  have hNeg : lam1 * (-Real.sqrt x0) + lam2 * x0 < 0 := by
    rw [hExpr]
    have hNumPos : 0 < lam1 ^ 2 := by
      nlinarith
    have hDenPos : 0 < (lam2 + 1) ^ 2 := by
      nlinarith [hlam2Plus1_pos]
    have hFracPos : 0 < lam1 ^ 2 / (lam2 + 1) ^ 2 := div_pos hNumPos hDenPos
    nlinarith
  exact (not_lt_of_ge hAtx0Real) hNeg

/-- When `lam1 = 0`, global nonnegativity forces `lam2 = 0`. -/
private lemma secondMultiplier_eq_zero
    (lam2 : ℝ)
    (hlam2 : 0 ≤ lam2)
    (hglobal : ∀ x : ℝ,
      (0 : EReal) ≤ ((0 : EReal) * negSqrtOnNonneg x + (lam2 : EReal) * realIdentity x)) :
    lam2 = 0 := by
  -- Evaluate at a negative point to force `0 ≤ -lam2`.
  have hAtNegOne := hglobal (-1)
  have hReal : 0 ≤ -lam2 := by
    have hE : ((0 : ℝ) : EReal) ≤ ((-lam2 : ℝ) : EReal) := by
      simpa [negSqrtOnNonneg, realIdentity, EReal.coe_mul, EReal.coe_add] using hAtNegOne
    exact (EReal.coe_le_coe_iff).1 hE
  linarith

/-- Zero multipliers satisfy the global inequality trivially. -/
private lemma zeroMultipliers_nonneg :
    ∀ x : ℝ, (0 : EReal) ≤ ((0 : EReal) * negSqrtOnNonneg x + (0 : EReal) * realIdentity x) := by
  -- Every term vanishes when both multipliers are zero.
  intro x
  simp [realIdentity]

/-- There is no point where both inequalities are strict. -/
private lemma not_exists_common_strictPoint :
    ¬ ∃ x : ℝ, negSqrtOnNonneg x < (0 : EReal) ∧ realIdentity x < (0 : EReal) := by
  rintro ⟨x, hx1, hx2⟩
  -- Convert `f₂(x) < 0` into the real inequality `x < 0`.
  have hxlt : x < 0 := by
    have hx2' : ((x : ℝ) : EReal) < ((0 : ℝ) : EReal) := by
      simpa [realIdentity] using hx2
    exact (EReal.coe_lt_coe_iff).1 hx2'
  -- On negative inputs, `f₁` is by definition `⊤`, contradicting `f₁(x) < 0`.
  have hxTop : negSqrtOnNonneg x = (⊤ : EReal) := by
    have hx_not_ge : ¬ 0 ≤ x := not_le.mpr hxlt
    simp [negSqrtOnNonneg, hx_not_ge]
  have hTopLt : (⊤ : EReal) < (0 : EReal) := by
    simpa [hxTop] using hx1
  exact (not_top_lt hTopLt)

/-- Under nonnegative multipliers, the global inequality
holds for all `x` iff both multipliers vanish. -/
private lemma globalNonneg_iff_zeroMultipliers
    (lam1 lam2 : ℝ)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    ((∀ x : ℝ,
        (0 : EReal) ≤
          ((lam1 : EReal) * negSqrtOnNonneg x + (lam2 : EReal) * realIdentity x)) ↔
      (lam1 = 0 ∧ lam2 = 0)) := by
  constructor
  · intro hglobal
    -- First force `lam1 = 0` from the global inequality.
    have hlam1zero :
        lam1 = 0 :=
      firstMultiplier_eq_zero lam1 lam2 hlam1 hlam2 hglobal
    -- Then specialize to the `lam1 = 0` case and force `lam2 = 0`.
    have hglobal0 : ∀ x : ℝ,
        (0 : EReal) ≤ ((0 : EReal) * negSqrtOnNonneg x + (lam2 : EReal) * realIdentity x) := by
      intro x
      simpa [hlam1zero] using hglobal x
    have hlam2zero :
        lam2 = 0 :=
      secondMultiplier_eq_zero lam2 hlam2 hglobal0
    exact ⟨hlam1zero, hlam2zero⟩
  · rintro ⟨hlam1zero, hlam2zero⟩
    -- Conversely, zero multipliers reduce to the trivial nonnegativity identity.
    intro x
    simpa [hlam1zero, hlam2zero] using
      zeroMultipliers_nonneg x

/-- The condition `ri C ⊆ dom f₁` fails when `C = ℝ`. -/
private lemma univ_not_subset_negSqrtDomain :
    ¬ ((Set.univ : Set ℝ) ⊆ {x : ℝ | negSqrtOnNonneg x < (⊤ : EReal)}) := by
  intro hsubset
  -- Use the negative witness `x = -1`, which lies in `ri C = univ`.
  have hNegOneMemUniv : (-1 : ℝ) ∈ (Set.univ : Set ℝ) := by
    simp
  have hAtNegOne : negSqrtOnNonneg (-1 : ℝ) < (⊤ : EReal) := by
    exact hsubset hNegOneMemUniv
  -- But for negative inputs, `f₁` is exactly `⊤`.
  have hNegOneTop : negSqrtOnNonneg (-1 : ℝ) = (⊤ : EReal) := by
    have hnot : ¬ 0 ≤ (-1 : ℝ) := by norm_num
    simp [negSqrtOnNonneg, hnot]
  have hlt : (⊤ : EReal) < (⊤ : EReal) := by
    simpa [hNegOneTop] using hAtNegOne
  exact (lt_irrefl (⊤ : EReal)) hlt

-- Proof sketch: (1) `f₂(x) < 0` forces `x < 0`, while `f₁(x) < 0` forces `x ≥ 0`,
-- so no `x` can satisfy both inequalities; (2) the global inequality for all `x`
-- implies `lam1 = lam2 = 0` by testing suitable positive/negative values; and
-- (3) `ri ℝ = ℝ`, but negative points are excluded from `dom f₁`, so the `ri`-domain
-- condition fails.
/-- For `C = ℝ`, consider the two convex extended-real functions given by
`f₁(x) = -sqrt(x)` for `x ≥ 0` and `f₁(x) = +∞` for `x < 0`, and `f₂(x) = x`.
Then there is no `x ∈ C` such that `f₁(x) < 0` and `f₂(x) < 0`; the only
nonnegative multipliers `lam1, lam2` satisfying
`lam1 * f₁(x) + lam2 * f₂(x) ≥ 0` for all `x ∈ C` are `lam1 = lam2 = 0`;
moreover, `ri C ⊆ dom f₁` fails. -/
theorem negSqrt_multiplier_counterexample :
    ConvexFunction (fun p : Fin 1 → ℝ => negSqrtOnNonneg (p 0)) ∧
      ConvexFunction (fun p : Fin 1 → ℝ => realIdentity (p 0)) ∧
      (¬ ∃ x : ℝ, negSqrtOnNonneg x < (0 : EReal) ∧ realIdentity x < (0 : EReal)) ∧
      (∀ lam1 lam2 : ℝ,
        0 ≤ lam1 →
          0 ≤ lam2 →
            ((∀ x : ℝ,
                (0 : EReal) ≤
                  ((lam1 : EReal) * negSqrtOnNonneg x + (lam2 : EReal) * realIdentity x)) ↔
              (lam1 = 0 ∧ lam2 = 0))) ∧
      ¬ ((Set.univ : Set ℝ) ⊆ {x : ℝ | negSqrtOnNonneg x < (⊤ : EReal)}) := by
  constructor
  · -- First conjunct: convexity of `f₁`.
    exact convexFunction_negSqrtOnNonneg
  constructor
  · -- Second conjunct: convexity of `f₂`.
    exact convexFunction_realIdentity
  constructor
  · -- Third conjunct: strict inequalities cannot hold simultaneously.
    exact not_exists_common_strictPoint
  constructor
  · -- Fourth conjunct: package existing multiplier lemmas as an iff.
    intro lam1 lam2 hlam1 hlam2
    exact globalNonneg_iff_zeroMultipliers lam1 lam2 hlam1 hlam2
  · -- Final conjunct: `ri C ⊆ dom f₁` fails via the witness `x = -1`.
    exact univ_not_subset_negSqrtDomain

end ConvexInequality
