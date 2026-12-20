/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.LinearProgramming.InteriorPoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The central path of a linear program

A central-path point is a strictly feasible primal-dual triple `(x, λ, s)`
whose coordinatewise products `x i * s i` all equal the same positive
parameter. The residual map records the primal and dual equation residuals
and these complementarity products.

At a fixed parameter, the central-path point is unique if the transpose
of the constraint matrix acts injectively on the dual multipliers.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

public section

noncomputable section

open Matrix

namespace LinearProgramming

variable {n m : ℕ}

/-- A triple `(x, λ, s)` is a `τ`-central-path point when it satisfies the affine primal-dual
equations together with the coordinatewise complementarity condition `x i * s i = τ` and strict
positivity of `x` and `s`. -/
@[expose] def IsCentralPathPoint
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (point : PrimalDual.State n m) : Prop :=
  point ∈ strictlyFeasibleSet A b c ∧
    ∀ i, point.x i * point.s i = τ

/-- The residual map whose vanishing and constant complementarity vector encode the central-path
system. It packages the dual residual, the primal residual, and the coordinatewise products
`x i * s i`. -/
@[expose] def centralResidualMap
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) : PrimalDual.State n m where
  x := WithLp.toLp 2 <| A.transpose.mulVec point.lam + point.s - c
  lam := WithLp.toLp 2 <| A.mulVec point.x - b
  s := WithLp.toLp 2 <| fun i ↦ point.x i * point.s i

/-- The primal-sized component of the residual state records the dual feasibility residual. -/
@[simp] theorem centralResidualMap_x_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin n) :
    (centralResidualMap A b c point).x i =
      (A.transpose.mulVec point.lam) i + point.s i - c i :=
  rfl

/-- The multiplier component of the residual state records the primal feasibility residual. -/
@[simp] theorem centralResidualMap_lam_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin m) :
    (centralResidualMap A b c point).lam i =
      (A.mulVec point.x) i - b i :=
  rfl

/-- The slack component of the residual state records the coordinatewise complementarity products. -/
@[simp] theorem centralResidualMap_s_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (point : PrimalDual.State n m) (i : Fin n) :
    (centralResidualMap A b c point).s i = point.x i * point.s i :=
  rfl

/-- The central path `𝒞` of the linear-program data `(A, b, c)` is the set of primal-dual-slack
triples `(x, λ, s)` that are `τ`-central-path points for some `τ > 0`. -/
@[expose] def centralPath
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) : Set (PrimalDual.State n m) :=
  {point | ∃ τ > 0, IsCentralPathPoint A b c τ point}

/-- Membership in `centralPath A b c` means that the point satisfies the `τ`-central-path system
for some positive parameter `τ`. -/
theorem mem_centralPath_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (point : PrimalDual.State n m) :
    point ∈ centralPath A b c ↔ ∃ τ > 0, IsCentralPathPoint A b c τ point := by
  rfl

/-- If `x₁, x₂ > 0` and the pairs `(x₁, s₁)` and `(x₂, s₂)` have the same product `τ`, then the
negative mixed difference is the scaled square `(τ * (x₁ - x₂)^2) / (x₁ * x₂)`. -/
private lemma negSubMulSub_eq_tau_mul_sq_div
    {τ x₁ x₂ s₁ s₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : x₁ * s₁ = τ) (h₂ : x₂ * s₂ = τ) :
    -((x₁ - x₂) * (s₁ - s₂)) = τ * (x₁ - x₂)^2 / (x₁ * x₂) := by
  have hx₁ne : x₁ ≠ 0 := hx₁.ne'
  have hx₂ne : x₂ ≠ 0 := hx₂.ne'
  -- Rewrite each slack coordinate as `τ / x` before clearing denominators.
  have hs₁ : s₁ = τ / x₁ := by
    apply (eq_div_iff hx₁ne).2
    simpa [mul_comm] using h₁
  have hs₂ : s₂ = τ / x₂ := by
    apply (eq_div_iff hx₂ne).2
    simpa [mul_comm] using h₂
  rw [hs₁, hs₂]
  field_simp [hx₁ne, hx₂ne]
  ring

/-- Two `τ`-central-path points coincide once
`λ ↦ Aᵀ λ` is injective. The affine equations force an orthogonality relation, and the common
complementarity value then collapses each coordinate difference. -/
lemma centralPathPoint_eq
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (p q : PrimalDual.State n m)
    (hAT : Function.Injective A.transpose.mulVec)
    (hp : IsCentralPathPoint A b c τ p)
    (hq : IsCentralPathPoint A b c τ q) :
    p = q := by
  rcases hp with ⟨hpMem, hpTau⟩
  rcases hq with ⟨hqMem, hqTau⟩
  rcases (mem_strictlyFeasibleSet_iff A b c p).1 hpMem with
    ⟨hpAx, hpDual, hpPosx, hpPoss⟩
  rcases (mem_strictlyFeasibleSet_iff A b c q).1 hqMem with
    ⟨hqAx, hqDual, hqPosx, hqPoss⟩
  -- Subtract the primal feasibility equations to get a zero right-hand side.
  have hAx : A.mulVec (fun i : Fin n ↦ p.x i - q.x i) = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib] using
      sub_eq_zero.mpr ((congr_fun hpAx i).trans (congr_fun hqAx i).symm)
  -- Subtract the dual feasibility equations to express the slack difference through `Aᵀ`.
  have hsumEq : A.transpose.mulVec p.lam + p.s = A.transpose.mulVec q.lam + q.s := by
    rw [hpDual, hqDual]
  have hATsub :
      A.transpose.mulVec (fun i : Fin m ↦ p.lam i - q.lam i) =
        fun i : Fin n ↦ q.s i - p.s i := by
    ext i
    have hi : (∑ x, A x i * p.lam x) + p.s i = (∑ x, A x i * q.lam x) + q.s i := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hsumEq i
    simpa [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib] using
      (show
        (∑ x, A x i * p.lam x) - (∑ x, A x i * q.lam x) = q.s i - p.s i by
        linarith)
  have hsSub :
      (fun i : Fin n ↦ p.s i - q.s i) =
        fun i : Fin n ↦ -((A.transpose.mulVec (fun i : Fin m ↦ p.lam i - q.lam i)) i) := by
    funext i
    have hi := congr_fun hATsub i
    linarith
  -- Pair the dual-difference identity with the primal-difference identity via dot products.
  have hdotZero :
      ((fun i : Fin n ↦ p.x i - q.x i) ⬝ᵥ fun i : Fin n ↦ p.s i - q.s i) = 0 := by
    calc
      ((fun i : Fin n ↦ p.x i - q.x i) ⬝ᵥ fun i : Fin n ↦ p.s i - q.s i)
          = ((fun i : Fin n ↦ p.x i - q.x i) ⬝ᵥ
              fun i : Fin n ↦
                -((A.transpose.mulVec (fun i : Fin m ↦ p.lam i - q.lam i)) i)) := by
              rw [hsSub]
      _ = -(((fun i : Fin n ↦ p.x i - q.x i) ⬝ᵥ
            (A.transpose.mulVec (fun i : Fin m ↦ p.lam i - q.lam i)))) := by
            simp [dotProduct]
      _ = -((A.mulVec (fun i : Fin n ↦ p.x i - q.x i)) ⬝ᵥ
            (fun i : Fin m ↦ p.lam i - q.lam i)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = -(0 ⬝ᵥ (fun i : Fin m ↦ p.lam i - q.lam i)) := by
            rw [hAx]
      _ = 0 := by
            simp
  have hsumZero : ∑ i, -((p.x i - q.x i) * (p.s i - q.s i)) = 0 := by
    simpa [dotProduct] using congrArg Neg.neg hdotZero
  -- Each coordinate contribution is nonnegative after the sign flip.
  have htermNonneg : ∀ i : Fin n, 0 ≤ -((p.x i - q.x i) * (p.s i - q.s i)) := by
    intro i
    have hτpos : 0 < τ := by
      nlinarith [hpPosx i, hpPoss i, hpTau i]
    rw [negSubMulSub_eq_tau_mul_sq_div (hpPosx i) (hqPosx i) (hpTau i) (hqTau i)]
    exact div_nonneg (mul_nonneg hτpos.le (sq_nonneg _))
      (mul_nonneg (hpPosx i).le (hqPosx i).le)
  have htermZero : ∀ i : Fin n, -((p.x i - q.x i) * (p.s i - q.s i)) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ htermNonneg j).1
      hsumZero i (Finset.mem_univ i)
  -- The coordinatewise square formula forces `x` to agree componentwise.
  have hxEq : p.x = q.x := by
    ext i
    have hFormula := negSubMulSub_eq_tau_mul_sq_div
      (hpPosx i) (hqPosx i) (hpTau i) (hqTau i)
    have hzeroDiv : τ * (p.x i - q.x i)^2 / (p.x i * q.x i) = 0 := by
      simpa [hFormula] using htermZero i
    have hnumZero : τ * (p.x i - q.x i)^2 = 0 := by
      exact (div_eq_zero_iff.mp hzeroDiv).resolve_right
        (mul_ne_zero (hpPosx i).ne' (hqPosx i).ne')
    have hτpos : 0 < τ := by
      nlinarith [hpPosx i, hpPoss i, hpTau i]
    have hsqZero : (p.x i - q.x i)^2 = 0 := by
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hnumZero).resolve_left hτpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsqZero)
  -- Once `x` is fixed, the common product `x_i s_i = τ` fixes `s` as well.
  have hsEq : p.s = q.s := by
    ext i
    have hxi : p.x i = q.x i := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hxEq
    have hmul : p.x i * p.s i = p.x i * q.s i := by
      calc
        p.x i * p.s i = τ := hpTau i
        _ = q.x i * q.s i := (hqTau i).symm
        _ = p.x i * q.s i := by rw [← hxi]
    exact mul_left_cancel₀ (hpPosx i).ne' hmul
  -- Injectivity of `λ ↦ Aᵀ λ` recovers the multiplier component.
  have hlamEqFun : p.lam.ofLp = q.lam.ofLp := by
    apply hAT
    simpa [hsEq] using hsumEq
  have hlamEq : p.lam = q.lam := by
    ext i
    exact congr_fun hlamEqFun i
  cases p
  cases q
  simp at hxEq hlamEq hsEq
  simp [hxEq, hlamEq, hsEq]

/-- A `τ`-central-path point is exactly a strictly feasible point whose complementarity residual
coordinates all equal `τ`. Strict feasibility supplies the two affine equations. -/
theorem isCentralPathPoint_iff_strictlyFeasible_and_residual_s
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (point : PrimalDual.State n m) :
    IsCentralPathPoint A b c τ point ↔
      point ∈ strictlyFeasibleSet A b c ∧
        (∀ i, (centralResidualMap A b c point).s i = τ) := by
  constructor
  · rintro ⟨hMem, hComp⟩
    constructor
    · exact hMem
    · intro i
      -- The `s`-component of `centralResidualMap` is the coordinatewise product `x_i s_i`.
      simpa using hComp i
  · rintro ⟨hMem, hComp⟩
    constructor
    · exact hMem
    · intro i
      -- Reinterpret the constant residual coordinate as the complementarity equation.
      simpa using hComp i

end LinearProgramming
