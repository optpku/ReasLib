/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
public import ReasLib.Analysis.Convex.ClosedProperFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subgradients and optimal values for matrix ADMM

At a finite minimizer of a closed proper convex function plus an affine
quadratic penalty, the negative gradient of the penalty is a subgradient of
the convex function. For the matrix-constrained two-block problem, a KKT
primal pair attains the infimum of the objective over the feasible set.
-/

@[expose] public section

namespace ADMM

/-- A finite minimizer of a convex objective plus an affine quadratic has the
expected first-order supporting normal for the convex term. -/
lemma isSubgradientAtOfAugmentedMinimizer {n m : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsClosedProperConvex φ)
    (L : Matrix (Fin m) (Fin n) ℝ) (d multiplier : Fin m → ℝ)
    {β : ℝ} (hβ : 0 < β) (x : Fin n → ℝ)
    (hmin : IsFiniteMinimizer
      (fun z ↦ φ z + dotProduct multiplier (L.mulVec z + d) +
        (((β / 2) * dotProduct (L.mulVec z + d) (L.mulVec z + d) : ℝ) : EReal)) x) :
    IsSubgradientAt φ
      (-L.transpose.mulVec (multiplier + β • (L.mulVec x + d))) x := by
  obtain ⟨cJ, hxJ, hminimum⟩ := (isFiniteMinimizer_iff _ _).mp hmin
  let rx := L.mulVec x + d
  let smoothX := dotProduct multiplier rx + (β / 2) * dotProduct rx rx
  have hxJ' : φ x + (smoothX : EReal) = (cJ : EReal) := by
    dsimp only [smoothX, rx]
    rw [EReal.coe_add, ← add_assoc]
    exact hxJ
  let cx := cJ - smoothX
  have hxvalue : φ x = (cx : EReal) := by
    have hcancel := congrArg (fun a : EReal ↦ a - (smoothX : EReal)) hxJ'
    simpa only [EReal.add_sub_cancel_right, ← EReal.coe_sub, cx] using hcancel
  rw [isSubgradientAt_iff]
  refine ⟨cx, hxvalue, ?_⟩
  intro z
  by_cases hztop : φ z = ⊤
  · rw [hztop]
    exact le_top
  · have hzbot : φ z ≠ ⊥ := hφ.ne_bot z
    let cz := (φ z).toReal
    have hzvalue : (cz : EReal) = φ z := EReal.coe_toReal hztop hzbot
    let rz := L.mulVec z + d
    let delta := rz - rx
    let Q := dotProduct delta delta
    let A := cz - cx + dotProduct (multiplier + β • rx) delta
    have hQ : 0 ≤ Q := by
      dsimp only [Q]
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (delta i)
    have hdirection (t : ℝ) (htpos : 0 < t) (htlt : t < 1) :
        0 ≤ A + (β / 2) * t * Q := by
      let w := (1 - t) • x + t • z
      have hxepi : (x, cx) ∈
          {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
        change φ x ≤ (cx : EReal)
        rw [hxvalue]
      have hzepi : (z, cz) ∈
          {p : (Fin n → ℝ) × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
        change φ z ≤ (cz : EReal)
        rw [hzvalue]
      have hcoeffsum : (1 - t) + t = 1 := by ring
      have hconvex := hφ.epigraph_convex hxepi hzepi
        (sub_nonneg.mpr htlt.le) htpos.le hcoeffsum
      have hφw : φ w ≤ (((1 - t) * cx + t * cz : ℝ) : EReal) := by
        simpa only [w, Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add,
          Prod.snd_add, Prod.fst, Prod.snd, smul_eq_mul] using hconvex
      have hresidual : L.mulVec w + d = rx + t • delta := by
        ext i
        simp only [w, rx, rz, delta, Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hsmooth :
          dotProduct multiplier (L.mulVec w + d) +
              (β / 2) * dotProduct (L.mulVec w + d) (L.mulVec w + d) =
            smoothX + t * dotProduct (multiplier + β • rx) delta +
              (β / 2) * t ^ 2 * Q := by
        rw [hresidual]
        simp only [smoothX, Q, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm rx delta]
        ring
      have hupper :
          φ w + dotProduct multiplier (L.mulVec w + d) +
              (((β / 2) * dotProduct (L.mulVec w + d) (L.mulVec w + d) : ℝ) : EReal) ≤
            (((1 - t) * cx + t * cz +
              (dotProduct multiplier (L.mulVec w + d) +
                (β / 2) * dotProduct (L.mulVec w + d) (L.mulVec w + d)) : ℝ) : EReal) := by
        let smoothW := dotProduct multiplier (L.mulVec w + d) +
          (β / 2) * dotProduct (L.mulVec w + d) (L.mulVec w + d)
        calc
          φ w + ((dotProduct multiplier (L.mulVec w + d) : ℝ) : EReal) +
              (((β / 2) * dotProduct (L.mulVec w + d) (L.mulVec w + d) : ℝ) : EReal) =
              φ w + (smoothW : EReal) := by
            dsimp only [smoothW]
            rw [EReal.coe_add, add_assoc]
          _ ≤ (((1 - t) * cx + t * cz : ℝ) : EReal) + (smoothW : EReal) :=
            (EReal.addLECancellable_coe smoothW).add_le_add_iff_right.mpr hφw
          _ = (((1 - t) * cx + t * cz + smoothW : ℝ) : EReal) := by
            exact (EReal.coe_add _ _).symm
      have hbound := (hminimum w).trans hupper
      rw [hxJ] at hbound
      rw [EReal.coe_le_coe_iff] at hbound
      dsimp only [A]
      rw [hsmooth] at hbound
      dsimp only [cx] at hbound
      nlinarith
    have hA : 0 ≤ A := by
      by_contra hAnot
      have hAneg : A < 0 := lt_of_not_ge hAnot
      have hhalfpos : (0 : ℝ) < 1 / 2 := by norm_num
      have hhalflt : (1 / 2 : ℝ) < 1 := by norm_num
      by_cases hQzero : Q = 0
      · have hhalf := hdirection (1 / 2) hhalfpos hhalflt
        rw [hQzero] at hhalf
        norm_num at hhalf
        exact hAnot hhalf
      · have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQzero)
        let t := min (1 / 2 : ℝ) (-A / (β * Q))
        have hdenom : 0 < β * Q := mul_pos hβ hQpos
        have htpos : 0 < t := by
          exact lt_min hhalfpos (div_pos (neg_pos.mpr hAneg) hdenom)
        have htlt : t < 1 := lt_of_le_of_lt (min_le_left _ _) hhalflt
        have htupper : t ≤ -A / (β * Q) := min_le_right _ _
        have hsmall := hdirection t htpos htlt
        have hmul := mul_le_mul_of_nonneg_right htupper (le_of_lt hdenom)
        dsimp only [t] at hsmall hmul
        rw [neg_div] at hsmall
        field_simp at hmul
        have hquad :
            β / 2 * min (1 / 2 : ℝ) (-(A / (β * Q))) * Q ≤ -A / 2 := by
          have htwo : (0 : ℝ) ≤ 2 := by norm_num
          calc
            β / 2 * min (1 / 2 : ℝ) (-(A / (β * Q))) * Q =
                (β * Q * min (1 / 2 : ℝ) (-(A / (β * Q)))) / 2 := by ring
            _ ≤ -A / 2 := div_le_div_of_nonneg_right hmul htwo
        nlinarith [hsmall, hquad]
    -- The directional inequality is exactly the desired supporting-plane inequality.
    rw [hxvalue, ← hzvalue, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdelta : L.mulVec (z - x) = delta := by
      rw [Matrix.mulVec_sub]
      ext i
      simp only [delta, rz, rx, Pi.sub_apply, Pi.add_apply]
      ring
    have hnormal :
        dotProduct (-L.transpose.mulVec (multiplier + β • rx)) (z - x) =
          -dotProduct (multiplier + β • rx) delta := by
      calc
        dotProduct (-L.transpose.mulVec (multiplier + β • rx)) (z - x) =
            -dotProduct (L.transpose.mulVec (multiplier + β • rx)) (z - x) := by
          rw [neg_dotProduct]
        _ = -dotProduct (z - x) (L.transpose.mulVec (multiplier + β • rx)) := by
          rw [dotProduct_comm]
        _ = -dotProduct (multiplier + β • rx) (L.mulVec (z - x)) := by
          rw [Matrix.dotProduct_transpose_mulVec]
        _ = -dotProduct (multiplier + β • rx) delta := by rw [hdelta]
    rw [hnormal]
    dsimp only [A] at hA
    linarith

end ADMM

namespace ADMM.Problem.IsKKT

/-- Every KKT primal pair attains the infimum defining the problem's optimal
value. -/
lemma optimalValue_eq_objective {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} {multiplier : Fin m → ℝ}
    (h : P.IsKKT x y multiplier) :
    P.optimalValue = P.objective x y := by
  apply le_antisymm (P.optimalValue_le x y h.feasible)
  rw [Problem.optimalValue]
  refine le_sInf ?_
  intro r hr
  obtain ⟨x', y', hfeasible', rfl⟩ := hr
  obtain ⟨cx, hxvalue, hxlower⟩ := (isSubgradientAt_iff _ _ _).mp h.firstStationary
  obtain ⟨cy, hyvalue, hylower⟩ := (isSubgradientAt_iff _ _ _).mp h.secondStationary
  have hfirst := hxlower x'
  have hsecond := hylower y'
  have hresidual : P.A.mulVec (x' - x) + P.B.mulVec (y' - y) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    ext i
    have hfeasible_i := congrFun h.feasible i
    have hfeasible_i' := congrFun hfeasible' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hfeasible_i hfeasible_i' ⊢
    linarith
  have hdot :
      dotProduct (-P.A.transpose.mulVec multiplier) (x' - x) +
          dotProduct (-P.B.transpose.mulVec multiplier) (y' - y) = 0 := by
    calc
      dotProduct (-P.A.transpose.mulVec multiplier) (x' - x) +
          dotProduct (-P.B.transpose.mulVec multiplier) (y' - y) =
          dotProduct (-multiplier) (P.A.mulVec (x' - x)) +
            dotProduct (-multiplier) (P.B.mulVec (y' - y)) := by
        congr 1
        · calc
            dotProduct (-P.A.transpose.mulVec multiplier) (x' - x) =
                dotProduct (x' - x) (-P.A.transpose.mulVec multiplier) :=
              dotProduct_comm _ _
            _ = dotProduct (x' - x) (P.A.transpose.mulVec (-multiplier)) := by
              rw [Matrix.mulVec_neg]
            _ = dotProduct (-multiplier) (P.A.mulVec (x' - x)) :=
              Matrix.dotProduct_transpose_mulVec P.A (x' - x) (-multiplier)
        · calc
            dotProduct (-P.B.transpose.mulVec multiplier) (y' - y) =
                dotProduct (y' - y) (-P.B.transpose.mulVec multiplier) :=
              dotProduct_comm _ _
            _ = dotProduct (y' - y) (P.B.transpose.mulVec (-multiplier)) := by
              rw [Matrix.mulVec_neg]
            _ = dotProduct (-multiplier) (P.B.mulVec (y' - y)) :=
              Matrix.dotProduct_transpose_mulVec P.B (y' - y) (-multiplier)
      _ = dotProduct (-multiplier)
          (P.A.mulVec (x' - x) + P.B.mulVec (y' - y)) := by
        rw [dotProduct_add]
      _ = 0 := by rw [hresidual, dotProduct_zero]
  have hx'bot : P.f x' ≠ ⊥ := by
    intro hx'bot
    rw [hxvalue, hx'bot, ← EReal.coe_add] at hfirst
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hfirst)
  have hy'bot : P.g y' ≠ ⊥ := by
    intro hy'bot
    rw [hyvalue, hy'bot, ← EReal.coe_add] at hsecond
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hsecond)
  by_cases hx'top : P.f x' = ⊤
  · rw [Problem.objective_apply P x' y', hx'top]
    simp [hy'bot]
  · by_cases hy'top : P.g y' = ⊤
    · rw [Problem.objective_apply P x' y', hy'top]
      simp [hx'bot]
    · let dx := (P.f x').toReal
      let dy := (P.g y').toReal
      have hx'value : (dx : EReal) = P.f x' := EReal.coe_toReal hx'top hx'bot
      have hy'value : (dy : EReal) = P.g y' := EReal.coe_toReal hy'top hy'bot
      rw [hxvalue, ← hx'value, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hfirst
      rw [hyvalue, ← hy'value, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hsecond
      rw [Problem.objective_apply, Problem.objective_apply, hxvalue, hyvalue,
        ← hx'value, ← hy'value, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith

end ADMM.Problem.IsKKT
