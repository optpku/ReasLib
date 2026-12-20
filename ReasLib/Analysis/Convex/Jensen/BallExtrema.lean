/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AffineMinorant.Proper
public import ReasLib.Analysis.Convex.Bifunction.Orientation
public import ReasLib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.Data.EReal.WeightedExtrema
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen inequalities for extrema over balls

A convex combination of points in two open balls of equal radius lies in the ball
of that radius centered at the same combination of their centers. This gives
Jensen concavity for the local supremum of a Jensen-concave extended-real function
and bounds the local infimum at a combined center by the infimum of weighted
values from the two original balls.

The module also relates Jensen convexity on the whole space to epigraph convexity,
treats extension by positive infinity outside a convex set, and gives estimates
for local extrema when infinite values occur or an affine lower bound is available.
-/

@[expose] public section

/-- Equal-radius balls are stable under the same convex combination as
their centers. -/
lemma ERealFunction.norm_convexCombination_sub_lt {n : ℕ}
    {x y w₁ w₂ : Fin n → ℝ} {r a b : ℝ}
    (hw₁ : ‖w₁ - x‖ < r) (hw₂ : ‖w₂ - y‖ < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • w₁ + b • w₂) - (a • x + b • y)‖ < r := by
  -- Rewrite the displacement around the convex-combination center into the same convex
  -- combination of the two displacements from the original centers.
  have hRewrite :
      (a • w₁ + b • w₂) - (a • x + b • y) = a • (w₁ - x) + b • (w₂ - y) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, smul_add]
  have hWeighted :
      a * ‖w₁ - x‖ + b * ‖w₂ - y‖ < r := by
    -- Reduce the weighted estimate to the strict radius bounds on the two endpoints.
    by_cases hZeroA : a = 0
    · subst hZeroA
      have hBOne : b = 1 := by linarith
      simp [hBOne, hw₂]
    · have hPosA : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using hZeroA)
      by_cases hZeroB : b = 0
      · subst hZeroB
        have hAOne : a = 1 := by linarith
        simp [hAOne, hw₁]
      · have hPosB : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hZeroB)
        have h₁ : a * ‖w₁ - x‖ < a * r := mul_lt_mul_of_pos_left hw₁ hPosA
        have h₂ : b * ‖w₂ - y‖ < b * r := mul_lt_mul_of_pos_left hw₂ hPosB
        have hRadius : a * r + b * r = r := by
          calc
            a * r + b * r = (a + b) * r := by ring
            _ = r := by rw [hab, one_mul]
        have hSum : a * ‖w₁ - x‖ + b * ‖w₂ - y‖ < a * r + b * r := add_lt_add h₁ h₂
        simpa [hRadius] using hSum
  -- The triangle inequality converts the vector estimate into the desired ball inclusion.
  rw [hRewrite]
  calc
    ‖a • (w₁ - x) + b • (w₂ - y)‖ ≤ ‖a • (w₁ - x)‖ + ‖b • (w₂ - y)‖ := norm_add_le _ _
    _ = |a| * ‖w₁ - x‖ + |b| * ‖w₂ - y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = a * ‖w₁ - x‖ + b * ‖w₂ - y‖ := by
      simp [abs_of_nonneg ha, abs_of_nonneg hb]
    _ < r := hWeighted

/-- Shrinking the radius makes the local infimum larger. -/
lemma ERealFunction.iInf_ball_antitone {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}
    {δ ε : {r : ℝ // 0 < r}} (hδε : δ.1 ≤ ε.1) :
    (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) ≤
      ⨅ w : {w : Fin n → ℝ // ‖w - x‖ < δ.1}, f w.1 := by
  -- Any witness in the smaller ball is also a witness in the larger ball.
  refine le_iInf ?_
  intro w
  have hwLarge : ‖w.1 - x‖ < ε.1 := lt_of_lt_of_le w.2 hδε
  let wLarge : {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨w.1, hwLarge⟩
  exact iInf_le _ wLarge

/-- Shrinking the radius makes the local supremum smaller. -/
lemma ERealFunction.iSup_ball_monotone {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}
    {δ ε : {r : ℝ // 0 < r}} (hδε : δ.1 ≤ ε.1) :
    (⨆ w : {w : Fin n → ℝ // ‖w - x‖ < δ.1}, f w.1) ≤
      ⨆ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1 := by
  -- Each witness in the smaller ball also contributes to the larger-ball supremum.
  refine iSup_le ?_
  intro w
  have hwLarge : ‖w.1 - x‖ < ε.1 := lt_of_lt_of_le w.2 hδε
  let wLarge : {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨w.1, hwLarge⟩
  exact le_iSup (fun q : {q : Fin n → ℝ // ‖q - x‖ < ε.1} => f q.1) wLarge
/-- Negating a convex `EReal`-valued section produces a concave one. -/
lemma ERealFunction.IsJensenConvexOn.neg {n : ℕ}
    {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → EReal}
    (hConv : ERealFunction.IsJensenConvexOn C f) :
    ERealFunction.IsJensenConcaveOn C (fun x ↦ -f x) := by
  intro x y hx hy a b ha hb hab hxy
  -- Start from Jensen for `f`, negate it, and then replace the negated weighted sum by the
  -- larger sum of the negated weighted terms.
  have hJensen :
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
    hConv (x := x) (y := y) hx hy ha hb hab hxy
  have hNegJensen :
      -((a : EReal) * f x + (b : EReal) * f y) ≤ -f (a • x + b • y) := by
    simpa using hJensen
  have hWeighted :
      (a : EReal) * (-f x) + (b : EReal) * (-f y) ≤
        -((a : EReal) * f x + (b : EReal) * f y) := by
    simpa [mul_neg, neg_mul] using
      (EReal.neg_add_neg_le_neg_add
        (x := (a : EReal) * f x) (y := (b : EReal) * f y))
  exact le_trans hWeighted hNegJensen

/-- A Jensen-concave function that avoids positive infinity on `C` has a Jensen-convex
negation on `C`. -/
theorem ERealFunction.IsJensenConcaveOn.neg_of_noTop
    {X : Type*} [AddCommMonoid X] [Module ℝ X] {C : Set X} {f : X → EReal}
    (hConc : ERealFunction.IsJensenConcaveOn C f) (hNoTop : ∀ x ∈ C, f x ≠ ⊤) :
    ERealFunction.IsJensenConvexOn C (fun x ↦ -f x) := by
  intro x y hx hy a b ha hb hab hxy
  -- Negate the Jensen inequality for `f` after first ruling out the `⊤` branches that would
  -- break `EReal.neg_add`.
  have hJensen :
      (a : EReal) * f x + (b : EReal) * f y ≤ f (a • x + b • y) :=
    hConc (x := x) (y := y) hx hy ha hb hab hxy
  have hTerm1_ne_top : (a : EReal) * f x ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot a), Or.inl ?_, Or.inl (EReal.coe_ne_top a), ?_⟩
    · exact_mod_cast ha
    · by_cases hZero : a = 0
      · left
        simp [hZero]
      · right
        exact hNoTop x hx
  have hTerm2_ne_top : (b : EReal) * f y ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot b), Or.inl ?_, Or.inl (EReal.coe_ne_top b), ?_⟩
    · exact_mod_cast hb
    · by_cases hZero : b = 0
      · left
        simp [hZero]
      · right
        exact hNoTop y hy
  have hNegJensen :
      -f (a • x + b • y) ≤ -((a : EReal) * f x + (b : EReal) * f y) := by
    simpa using hJensen
  have hNegWeighted :
      -((a : EReal) * f x + (b : EReal) * f y) =
        (a : EReal) * (-f x) + (b : EReal) * (-f y) := by
    -- With the `⊤` branches removed, negation distributes across the weighted sum exactly.
    have hNegAdd :=
      EReal.neg_add (x := (a : EReal) * f x) (y := (b : EReal) * f y)
        (Or.inr hTerm2_ne_top) (Or.inl hTerm1_ne_top)
    simpa [sub_eq_add_neg, mul_neg, neg_mul, add_comm] using hNegAdd
  calc
    -f (a • x + b • y) ≤ -((a : EReal) * f x + (b : EReal) * f y) := hNegJensen
    _ = (a : EReal) * (-f x) + (b : EReal) * (-f y) := hNegWeighted

/-- The local Jensen predicate on `Set.univ` gives the usual convex
epigraph. -/
lemma ERealFunction.convexFunction_of_jensenConvexOn_univ {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hConv : ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f) :
    ConvexFunction f := by
  unfold ConvexFunction ConvexFunctionOn epigraph
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hpUniv, hpHeight⟩
  rcases hq with ⟨hqUniv, hqHeight⟩
  constructor
  · show a • p.1 + b • q.1 ∈ (Set.univ : Set (Fin n → ℝ))
    simp
  have hNonnegA : (0 : EReal) ≤ (a : EReal) := by
    exact_mod_cast ha
  have hNonnegB : (0 : EReal) ≤ (b : EReal) := by
    exact_mod_cast hb
  have hJensen :
      f (a • p.1 + b • q.1) ≤ (a : EReal) * f p.1 + (b : EReal) * f q.1 :=
    hConv (x := p.1) (y := q.1)
      (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab (Set.mem_univ _)
  have hHeight :
      (a : EReal) * f p.1 + (b : EReal) * f q.1 ≤
        (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hpHeight hNonnegA)
      (mul_le_mul_of_nonneg_left hqHeight hNonnegB)
  calc
    f (a • p.1 + b • q.1) ≤ (a : EReal) * f p.1 + (b : EReal) * f q.1 := hJensen
    _ ≤ (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) := hHeight
    _ = (((a • p + b • q).2 : ℝ) : EReal) := by
      simp [smul_eq_mul, EReal.coe_add, EReal.coe_mul, add_comm, add_left_comm, add_assoc]

/-- A global `ConvexFunction` immediately yields the local Jensen
predicate on `Set.univ` as soon as `⊥` never occurs. -/
lemma ERealFunction.isJensenConvexOn_univ_of_convexFunction {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hConv : ConvexFunction f)
    (hNoBot : ∀ x, f x ≠ ⊥) :
    ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f := by
  have hConvOn : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    simpa [ConvexFunction] using hConv
  have hJensen :=
    (convexFunctionOn_univ_iff_jensen_inequality (f := f) hNoBot).1 hConvOn
  intro x y hx hy a b ha hb hab hxy
  let w : Fin 2 → ℝ := fun i => if i = 0 then a else b
  let z : Fin 2 → Fin n → ℝ := fun i => if i = 0 then x else y
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w, ha, hb]
  have hsum : Finset.univ.sum w = 1 := by
    simp [w, hab, Fin.sum_univ_two]
  have hTwoPoint := hJensen 2 w z hw hsum
  simpa [w, z, Fin.sum_univ_two] using hTwoPoint

/-- If a local supremum over a ball is `⊥`, then every point in that
ball already has value `⊥`. -/
lemma ERealFunction.eq_bot_of_iSup_ball_eq_bot {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {ε : {r : ℝ // 0 < r}}
    (hBot : (⨆ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) = ⊥) :
    ∀ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1 = ⊥ := by
  intro w
  -- Compare the point value to the enclosing local supremum and simplify the `⊥` hypothesis.
  have hwLe :
      f w.1 ≤ ⨆ q : {q : Fin n → ℝ // ‖q - x‖ < ε.1}, f q.1 :=
    le_iSup (fun q : {q : Fin n → ℝ // ‖q - x‖ < ε.1} => f q.1) w
  have hwBot : f w.1 ≤ (⊥ : EReal) := by
    simpa [hBot] using hwLe
  exact le_bot_iff.mp hwBot

/-- If a local infimum over a ball is `⊤`, then every point in that
ball already has value `⊤`. -/
lemma ERealFunction.eq_top_of_iInf_ball_eq_top {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {ε : {r : ℝ // 0 < r}}
    (hTop : (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) = ⊤) :
    ∀ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1 = ⊤ := by
  intro w
  -- Compare the point value to the enclosing local infimum and simplify the `⊤` hypothesis.
  have hwGe :
      (⊤ : EReal) ≤ f w.1 := by
    simpa [hTop] using
      (iInf_le (fun q : {q : Fin n → ℝ // ‖q - x‖ < ε.1} => f q.1) w)
  exact top_le_iff.mp hwGe

/-- If a local infimum over a ball is `⊥`, then every strict upper bound
on `⊥` is beaten by some point in that ball. -/
lemma ERealFunction.exists_lt_of_iInf_ball_eq_bot {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}
    (hBot : (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) = ⊥) :
    ∀ {z : EReal}, (⊥ : EReal) < z → ∃ w : Fin n → ℝ, ‖w - x‖ < ε.1 ∧ f w < z := by
  intro z hz
  let wx : {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨x, by simpa using ε.2⟩
  -- Local instance justification (proof-local temporary data): the center witnesses this open ball.
  letI : Nonempty {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨wx⟩
  -- Rewrite the `⊥`-valued local infimum as a strict inequality and extract a point from
  -- `iInf_lt_iff`.
  have hlt :
      (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) < z := by
    simpa [hBot] using hz
  rcases iInf_lt_iff.mp hlt with ⟨w, hw⟩
  exact ⟨w.1, w.2, hw⟩

/-- An actual `⊥`-valued witness in the `x`-ball already forces the
target fixed-radius local infimum to be `⊥`. -/
lemma ERealFunction.iInf_ball_combo_eq_bot_of_witness {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal}
    {x y w : Fin n → ℝ} {a b : ℝ}
    (hConv : ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hPosA : 0 < a)
    (hw : ‖w - x‖ < ε.1) (hfwBot : f w = ⊥) :
    (⨅ z : {z : Fin n → ℝ // ‖z - (a • x + b • y)‖ < ε.1}, f z.1) = ⊥ := by
  have hBall :
      ‖(a • w + b • y) - (a • x + b • y)‖ < ε.1 := by
    -- Keep the `y`-endpoint fixed at the center of its ball and move only the `x`-endpoint
    -- witness carrying the value `⊥`.
    simpa using
      ERealFunction.norm_convexCombination_sub_lt
        (x := x) (y := y) (w₁ := w) (w₂ := y) (r := ε.1)
        hw (by simpa using ε.2) ha hb hab
  let zCombo : {z : Fin n → ℝ // ‖z - (a • x + b • y)‖ < ε.1} :=
    ⟨a • w + b • y, hBall⟩
  have hPoint :
      (⨅ z : {z : Fin n → ℝ // ‖z - (a • x + b • y)‖ < ε.1}, f z.1) ≤ f zCombo.1 :=
    iInf_le (fun z : {z : Fin n → ℝ // ‖z - (a • x + b • y)‖ < ε.1} => f z.1) zCombo
  have hJensen :
      f (a • w + b • y) ≤ (a : EReal) * f w + (b : EReal) * f y :=
    hConv (x := w) (y := y) (Set.mem_univ _) (Set.mem_univ _) ha hb hab (Set.mem_univ _)
  have hComboBot : f (a • w + b • y) = ⊥ := by
    -- Once one endpoint value is exactly `⊥`, the weighted sum on the right collapses to `⊥`.
    have hLeBot : f (a • w + b • y) ≤ (⊥ : EReal) := by
      calc
        f (a • w + b • y) ≤ (a : EReal) * f w + (b : EReal) * f y := hJensen
        _ = ⊥ := by simp [hfwBot, EReal.coe_mul_bot_of_pos hPosA]
    exact le_bot_iff.mp hLeBot
  have hInfLeBot :
      (⨅ z : {z : Fin n → ℝ // ‖z - (a • x + b • y)‖ < ε.1}, f z.1) ≤ (⊥ : EReal) := by
    exact le_trans hPoint (by simpa [zCombo, hComboBot])
  exact le_antisymm hInfLeBot bot_le

open Classical in
/-- Extending a convex function by `⊤` outside a convex set preserves
Jensen convexity as soon as the original function never takes the value `⊥` on that set. -/
lemma ERealFunction.isJensenConvexOn_extend_top {n : ℕ}
    {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → EReal}
    (hCconv : Convex ℝ C)
    (hConv : ERealFunction.IsJensenConvexOn C f)
    (hNoBot : ∀ z ∈ C, f z ≠ (⊥ : EReal)) :
    ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ))
      (fun z => if z ∈ C then f z else ⊤) := by
  intro x y hx hy a b ha hb hab hxy
  by_cases hZeroA : a = 0
  · have hBOne : b = 1 := by linarith
    subst hZeroA
    subst hBOne
    simp
  by_cases hZeroB : b = 0
  · have hAOne : a = 1 := by linarith
    subst hZeroB
    subst hAOne
    simp
  have hPosA : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using hZeroA)
  have hPosB : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hZeroB)
  by_cases hxC : x ∈ C
  · by_cases hyC : y ∈ C
    · have hxyC : a • x + b • y ∈ C := hCconv hxC hyC ha hb hab
      simpa [hxC, hyC, hxyC] using hConv hxC hyC ha hb hab hxyC
    · have hLeftNeBot : (a : EReal) * (if x ∈ C then f x else ⊤) ≠ (⊥ : EReal) := by
        simpa [hxC] using EReal.coe_mul_ne_bot_of_pos hPosA (hNoBot x hxC)
      have hRightTop : (b : EReal) * (if y ∈ C then f y else ⊤) = ⊤ := by
        simpa [hyC] using (EReal.coe_mul_top_of_pos (x := b) hPosB)
      have hRhsTop :
          (a : EReal) * (if x ∈ C then f x else ⊤) +
            (b : EReal) * (if y ∈ C then f y else ⊤) = ⊤ := by
        rw [hRightTop]
        exact EReal.add_top_of_ne_bot hLeftNeBot
      by_cases hxyC : a • x + b • y ∈ C
      · calc
          (if a • x + b • y ∈ C then f (a • x + b • y) else ⊤)
              = f (a • x + b • y) := by simp [hxyC]
          _ ≤ ⊤ := le_top
          _ = (a : EReal) * (if x ∈ C then f x else ⊤) +
                (b : EReal) * (if y ∈ C then f y else ⊤) := hRhsTop.symm
      · simpa [hxyC] using (le_of_eq hRhsTop.symm)
  · by_cases hyC : y ∈ C
    · have hLeftTop : (a : EReal) * (if x ∈ C then f x else ⊤) = ⊤ := by
        simpa [hxC] using (EReal.coe_mul_top_of_pos (x := a) hPosA)
      have hRightNeBot : (b : EReal) * (if y ∈ C then f y else ⊤) ≠ (⊥ : EReal) := by
        simpa [hyC] using EReal.coe_mul_ne_bot_of_pos hPosB (hNoBot y hyC)
      have hRhsTop :
          (a : EReal) * (if x ∈ C then f x else ⊤) +
            (b : EReal) * (if y ∈ C then f y else ⊤) = ⊤ := by
        rw [hLeftTop]
        exact EReal.top_add_of_ne_bot hRightNeBot
      by_cases hxyC : a • x + b • y ∈ C
      · calc
          (if a • x + b • y ∈ C then f (a • x + b • y) else ⊤)
              = f (a • x + b • y) := by simp [hxyC]
          _ ≤ ⊤ := le_top
          _ = (a : EReal) * (if x ∈ C then f x else ⊤) +
                (b : EReal) * (if y ∈ C then f y else ⊤) := hRhsTop.symm
      · simpa [hxyC] using (le_of_eq hRhsTop.symm)
    · have hLeftTop : (a : EReal) * (if x ∈ C then f x else ⊤) = ⊤ := by
        simpa [hxC] using (EReal.coe_mul_top_of_pos (x := a) hPosA)
      have hRightTop : (b : EReal) * (if y ∈ C then f y else ⊤) = ⊤ := by
        simpa [hyC] using (EReal.coe_mul_top_of_pos (x := b) hPosB)
      have hRhsTop :
          (a : EReal) * (if x ∈ C then f x else ⊤) +
            (b : EReal) * (if y ∈ C then f y else ⊤) = ⊤ := by
        rw [hLeftTop]
        exact EReal.top_add_of_ne_bot (by simpa [hRightTop])
      by_cases hxyC : a • x + b • y ∈ C
      · calc
          (if a • x + b • y ∈ C then f (a • x + b • y) else ⊤)
              = f (a • x + b • y) := by simp [hxyC]
          _ ≤ ⊤ := le_top
          _ = (a : EReal) * (if x ∈ C then f x else ⊤) +
                (b : EReal) * (if y ∈ C then f y else ⊤) := hRhsTop.symm
      · simpa [hxyC] using (le_of_eq hRhsTop.symm)

/-- An affine lower bound gives a uniform finite lower bound on any open
ball around `x`. -/
lemma ERealFunction.affine_lowerBound_on_ball {n : ℕ}
    (ε : {r : ℝ // 0 < r}) (x b : Fin n → ℝ) (β : ℝ)
    {w : Fin n → ℝ} (hw : ‖w - x‖ < ε.1) :
    (((-((‖x‖ + ε.1) * (Finset.univ.sum fun i : Fin n => |b i|)) - β : ℝ)) : EReal) ≤
      ((w ⬝ᵥ b - β : ℝ) : EReal) := by
  let S : ℝ := Finset.univ.sum fun i : Fin n => |b i|
  have hnorm : ‖w‖ ≤ ‖x‖ + ε.1 := by
    calc
      ‖w‖ = ‖(w - x) + x‖ := by abel_nf
      _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ε.1 + ‖x‖ := by linarith
      _ = ‖x‖ + ε.1 := by ring
  have hsumNonneg : 0 ≤ S := by
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hmul : ‖w‖ * S ≤ (‖x‖ + ε.1) * S :=
    mul_le_mul_of_nonneg_right hnorm hsumNonneg
  have hdotLower' : -(‖w‖ * S) ≤ w ⬝ᵥ b := by
    have hupper := dotProduct_le_norm_mul_sum_abs (x := -w) (y := b)
    have hupper' : -(w ⬝ᵥ b) ≤ ‖w‖ * S := by
      simpa [dotProduct, S] using hupper
    linarith
  have hdotLower : -((‖x‖ + ε.1) * S) ≤ w ⬝ᵥ b := by
    linarith
  have hReal : -((‖x‖ + ε.1) * S) - β ≤ w ⬝ᵥ b - β := sub_le_sub_right hdotLower β
  exact_mod_cast hReal

/-- In the mixed endpoint case the infimum on the ball about the convex combination is bottom. -/
lemma ERealFunction.iInf_ball_combo_eq_bot_of_mixed {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal}
    {x y : Fin n → ℝ} {a b : ℝ}
    (hConv : ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hPosA : 0 < a) (_hPosB : 0 < b)
    (hLocalInfXBot : (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) = ⊥)
    (_hLocalInfYTop : (⨅ w : {w : Fin n → ℝ // ‖w - y‖ < ε.1}, f w.1) = ⊤) :
    (⨅ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1) = ⊥ := by
  have hBotWitness :
      ∃ w : Fin n → ℝ, ‖w - x‖ < ε.1 ∧ f w = (⊥ : EReal) := by
    by_contra hNoWitness
    have hNoBotOnBall : ∀ w : Fin n → ℝ, ‖w - x‖ < ε.1 → f w ≠ (⊥ : EReal) := by
      intro w hw
      exact fun hwBot => hNoWitness ⟨w, hw, hwBot⟩
    let fBall : (Fin n → ℝ) → EReal :=
      fun z => if ‖z - x‖ < ε.1 then f z else ⊤
    have hBallConv :
        ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) fBall :=
      ERealFunction.isJensenConvexOn_extend_top
        (C := Metric.ball x ε.1) (f := f)
        (by simpa using convex_ball x ε.1)
        (by
          intro u v hu hv a b ha hb hab huv
          exact hConv (Set.mem_univ u) (Set.mem_univ v) ha hb hab (Set.mem_univ _))
        (by
          intro z hz
          exact hNoBotOnBall z (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
    have hBallProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) fBall := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [ConvexFunction] using
          ERealFunction.convexFunction_of_jensenConvexOn_univ hBallConv
      · rcases ERealFunction.exists_lt_of_iInf_ball_eq_bot
            (ε := ε) (f := f) (x := x) hLocalInfXBot (z := (0 : EReal))
            (by simp) with ⟨w, hwBall, hwLt⟩
        refine ⟨(w, 0), ?_⟩
        constructor
        · exact Set.mem_univ w
        · have hwLe : f w ≤ (0 : EReal) := le_of_lt hwLt
          simpa [fBall, hwBall] using hwLe
      · intro z hzUniv
        by_cases hzBall : ‖z - x‖ < ε.1
        · simpa [fBall, hzBall] using hNoBotOnBall z hzBall
        · simp [fBall, hzBall]
    rcases properConvexFunctionOn_exists_linear_lowerBound hBallProper with ⟨b, β, hLower⟩
    let m : ℝ := -((‖x‖ + ε.1) * (Finset.univ.sum fun i : Fin n => |b i|)) - β
    have hLocalInfLower : ((m : ℝ) : EReal) ≤
        (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) := by
      refine le_iInf ?_
      intro w
      have hAffineLower :
          ((w.1 ⬝ᵥ b - β : ℝ) : EReal) ≤ fBall w.1 := by
        simpa using hLower w.1
      have hUniformLower :
          ((m : ℝ) : EReal) ≤ ((w.1 ⬝ᵥ b - β : ℝ) : EReal) :=
        ERealFunction.affine_lowerBound_on_ball
          (ε := ε) (x := x) (b := b) (β := β) w.2
      have hBallEq : fBall w.1 = f w.1 := by
        simp [fBall, w.2]
      exact le_trans hUniformLower (by simpa [hBallEq] using hAffineLower)
    have hImpossible : ¬ ((m : ℝ) : EReal) ≤ (⊥ : EReal) := by
      simp
    exact hImpossible (by simpa [hLocalInfXBot] using hLocalInfLower)
  rcases hBotWitness with ⟨w, hwBall, hwBot⟩
  exact
    ERealFunction.iInf_ball_combo_eq_bot_of_witness
      (ε := ε) (f := f) (x := x) (y := y) (w := w) hConv ha hb hab hPosA hwBall hwBot

/-- The mixed endpoint case satisfies the fixed-radius Jensen bound. -/
lemma ERealFunction.iInf_ball_combo_le_of_mixed {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal}
    {x y : Fin n → ℝ} {a b : ℝ}
    (hConv : ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hPosA : 0 < a) (hPosB : 0 < b)
    (hLocalInfXBot : (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) = ⊥)
    (hLocalInfYTop : (⨅ w : {w : Fin n → ℝ // ‖w - y‖ < ε.1}, f w.1) = ⊤) :
    (⨅ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1) ≤
      (a : EReal) * (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) +
        (b : EReal) * (⨅ w : {w : Fin n → ℝ // ‖w - y‖ < ε.1}, f w.1) := by
  -- Reduce the branch to the exact-collapse theorem, after which the right-hand side simplifies
  -- to `⊥` because the positive `x`-weight multiplies the `⊥` endpoint local infimum.
  have hTargetBot :
      (⨅ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1) = ⊥ :=
    ERealFunction.iInf_ball_combo_eq_bot_of_mixed
      (ε := ε) (f := f) (x := x) (y := y) hConv ha hb hab hPosA hPosB
      hLocalInfXBot hLocalInfYTop
  have hRhsBot :
      (a : EReal) * (⨅ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) +
          (b : EReal) * (⨅ w : {w : Fin n → ℝ // ‖w - y‖ < ε.1}, f w.1) = ⊥ := by
    simp [hLocalInfXBot, hLocalInfYTop, EReal.coe_mul_bot_of_pos hPosA]
  rw [hTargetBot, hRhsBot]


/-- At a fixed radius, local suprema preserve concavity. -/
lemma ERealFunction.isJensenConcaveOn_iSup_ball {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal}
    (hConc : ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ)) f) :
    ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ))
      (fun x ↦ ⨆ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1) := by
  intro x y hx hy a b ha hb hab hz
  by_cases hZeroA : a = 0
  · have hBOne : b = 1 := by linarith
    -- When the first weight vanishes, the Jensen inequality reduces to the second endpoint.
    subst hZeroA
    subst hBOne
    simpa using
      (fun w hw =>
        le_iSup
          (fun q : {q : Fin n → ℝ // ‖q - (0 • x + 1 • y)‖ < ε.1} => f q.1)
          ⟨w, by simpa using hw⟩)
  by_cases hZeroB : b = 0
  · have hAOne : a = 1 := by linarith
    -- The symmetric zero-weight case reduces to the first endpoint.
    subst hZeroB
    subst hAOne
    simpa using
      (fun w hw =>
        le_iSup
          (fun q : {q : Fin n → ℝ // ‖q - (1 • x + 0 • y)‖ < ε.1} => f q.1)
          ⟨w, by simpa using hw⟩)
  have hPosA : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using hZeroA)
  have hPosB : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hZeroB)
  let wx : {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨x, by simpa using ε.2⟩
  let wy : {w : Fin n → ℝ // ‖w - y‖ < ε.1} := ⟨y, by simpa using ε.2⟩
  -- Local instance justification (proof-local temporary data): the center witnesses this open ball.
  letI : Nonempty {w : Fin n → ℝ // ‖w - x‖ < ε.1} := ⟨wx⟩
  -- Local instance justification (proof-local temporary data): the center witnesses this open ball.
  letI : Nonempty {w : Fin n → ℝ // ‖w - y‖ < ε.1} := ⟨wy⟩
  have hProduct :
      ((a : EReal) * (⨆ w : {w : Fin n → ℝ // ‖w - x‖ < ε.1}, f w.1)) +
          ((b : EReal) * (⨆ w : {w : Fin n → ℝ // ‖w - y‖ < ε.1}, f w.1)) ≤
        ⨆ p :
            {w : Fin n → ℝ // ‖w - x‖ < ε.1} ×
              {w : Fin n → ℝ // ‖w - y‖ < ε.1},
          (a : EReal) * f p.1.1 + (b : EReal) * f p.2.1 := by
    -- Combine independent near-maximizers from the two endpoint balls into one product witness.
    simpa using EReal.add_weighted_iSup_le_iSup_prod hPosA hPosB
      (f := fun w : {w : Fin n → ℝ // ‖w - x‖ < ε.1} => f w.1)
      (g := fun w : {w : Fin n → ℝ // ‖w - y‖ < ε.1} => f w.1)
  have hJensenOnProduct :
      (⨆ p :
          {w : Fin n → ℝ // ‖w - x‖ < ε.1} ×
            {w : Fin n → ℝ // ‖w - y‖ < ε.1},
        (a : EReal) * f p.1.1 + (b : EReal) * f p.2.1) ≤
        ⨆ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1 := by
    -- Each pair of endpoint witnesses produces a witness in the target ball by the same
    -- convex combination, and concavity compares the values at those three points.
    refine iSup_le ?_
    intro p
    rcases p with ⟨w₁, w₂⟩
    have hBall :
        ‖(a • w₁.1 + b • w₂.1) - (a • x + b • y)‖ < ε.1 :=
      ERealFunction.norm_convexCombination_sub_lt w₁.2 w₂.2 ha hb hab
    let wCombo : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1} :=
      ⟨a • w₁.1 + b • w₂.1, hBall⟩
    have hConcavity :
        (a : EReal) * f w₁.1 + (b : EReal) * f w₂.1 ≤ f (a • w₁.1 + b • w₂.1) :=
      hConc (x := w₁.1) (y := w₂.1) (Set.mem_univ _) (Set.mem_univ _) ha hb hab (Set.mem_univ _)
    exact le_trans hConcavity
      (le_iSup (fun w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1} => f w.1) wCombo)
  exact le_trans hProduct hJensenOnProduct

/-- At a fixed radius, local infima preserve convexity. -/
lemma ERealFunction.iInf_ball_combo_le_iInf_prod {n : ℕ}
    (ε : {r : ℝ // 0 < r}) {f : (Fin n → ℝ) → EReal}
    {x y : Fin n → ℝ} {a b : ℝ}
    (hConv : ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (⨅ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1) ≤
      ⨅ p :
          {w : Fin n → ℝ // ‖w - x‖ < ε.1} ×
            {w : Fin n → ℝ // ‖w - y‖ < ε.1},
        (a : EReal) * f p.1.1 + (b : EReal) * f p.2.1 := by
  -- Each pair of endpoint witnesses gives one witness in the target ball, and Jensen compares
  -- the corresponding function values.
  refine le_iInf ?_
  intro p
  rcases p with ⟨w₁, w₂⟩
  have hBall :
      ‖(a • w₁.1 + b • w₂.1) - (a • x + b • y)‖ < ε.1 :=
    ERealFunction.norm_convexCombination_sub_lt w₁.2 w₂.2 ha hb hab
  let wCombo : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1} :=
    ⟨a • w₁.1 + b • w₂.1, hBall⟩
  have hPoint :
      (⨅ w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1}, f w.1) ≤ f wCombo.1 :=
    iInf_le
      (fun w : {w : Fin n → ℝ // ‖w - (a • x + b • y)‖ < ε.1} => f w.1)
      wCombo
  have hJensen :
      f (a • w₁.1 + b • w₂.1) ≤ (a : EReal) * f w₁.1 + (b : EReal) * f w₂.1 :=
    hConv (x := w₁.1) (y := w₂.1) (Set.mem_univ _) (Set.mem_univ _) ha hb hab (Set.mem_univ _)
  exact le_trans hPoint (by simpa [wCombo] using hJensen)
