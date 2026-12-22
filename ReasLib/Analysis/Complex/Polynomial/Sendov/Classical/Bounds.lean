/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Defs
public import ReasLib.Algebra.Order.Ring.Quadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecialFunctions.QuadraticPowers

/-!
# Bounds for the classical Sendov reduction

Feasibility and endpoint identities give bounds on the normalized quadratic.
These bounds complement the comparison of the numerical quantity with an upper bound on its
interval integral.
-/

public section

namespace Sendov.Classical

variable {n : ℕ} {α t : ℝ}

/-- At a successor degree the real degree shift is the predecessor. -/
lemma M_succ (k : ℕ) : M (k + 1) = (k : ℝ) := by
  simp [M]

/-- At degree `k + 1` the denominator of the squared-radius parameter is `k`. -/
lemma A_succ (k : ℕ) (α : ℝ) : A (k + 1) α = 1 - 2 * α / (k : ℝ) := by
  rw [A, M_succ]

/-- The real degree shift `M n = (n : ℝ) - 1` is positive for `2 ≤ n`. -/
lemma M_pos (hn : 2 ≤ n) : 0 < M n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [M]
  linarith

/-- The denominator `3 + α` is positive for nonnegative real `α`. -/
lemma three_add_pos (hα : 0 ≤ α) : (0 : ℝ) < 3 + α := by linarith

/-- The quadratic `Q n α` uses `c n α` and `A n α` as the coefficients of the
normalized quadratic. -/
lemma Q_eq_normalizedQuadratic (n : ℕ) (α t : ℝ) :
    Q n α t = Real.normalizedQuadratic (c n α) (A n α) t := rfl

/-- The quadratic `Q n α t` is the square of `1 - c n α * t` plus
`t ^ 2` weighted by the feasibility gap `A n α - c n α ^ 2`. -/
lemma Q_eq (n : ℕ) (α t : ℝ) :
    Q n α t = (1 - c n α * t) ^ 2 + (A n α - c n α ^ 2) * t ^ 2 := by
  rw [Q_eq_normalizedQuadratic]
  exact Real.normalizedQuadratic_eq_sq_add (c n α) (A n α) t

/-- The feasibility inequality `c n α ^ 2 ≤ A n α` forces the squared-radius
coefficient `A n α` to be nonnegative. -/
lemma A_nonneg (hfeas : c n α ^ 2 ≤ A n α) : 0 ≤ A n α :=
  le_trans (sq_nonneg _) hfeas

/-- For `2 ≤ n`, substituting `α = M n * (1 - a ^ 2) / 2` in the normalized
quadratic's squared-radius coefficient gives `A n α = a ^ 2`. -/
lemma A_eq_sq {n : ℕ} {a α : ℝ} (hn : 2 ≤ n)
    (hα : α = M n * (1 - a ^ 2) / 2) : A n α = a ^ 2 := by
  have hM : M n ≠ 0 := (M_pos hn).ne'
  simp only [A, hα]
  field_simp
  ring

/-- For `2 ≤ n` and `0 ≤ a < 1`, the normalized parameter
`α = M n * (1 - a ^ 2) / 2` is positive. -/
lemma alpha_pos {n : ℕ} {a α : ℝ} (hn : 2 ≤ n) (ha1 : a < 1) (_ha0 : 0 ≤ a)
    (hα : α = M n * (1 - a ^ 2) / 2) : 0 < α := by
  have hM : 0 < M n := M_pos hn
  rw [hα]
  have : 0 < 1 - a ^ 2 := by
    nlinarith [mul_nonneg _ha0 (sub_nonneg.mpr ha1.le)]
  positivity

/-- For `2 ≤ n` and any real radius parameter `a`, the normalized parameter
`α = M n * (1 - a ^ 2) / 2` is at most `M n / 2`. -/
lemma alpha_le_half {n : ℕ} {a α : ℝ} (hn : 2 ≤ n) (hα : α = M n * (1 - a ^ 2) / 2) :
    α ≤ M n / 2 := by
  have hM : 0 < M n := M_pos hn
  rw [hα]
  nlinarith [mul_nonneg hM.le (sq_nonneg a)]

/-- For `2 ≤ n`, feasibility bounds `α` by `M n / 2 = (n - 1) / 2` in ℝ,
since it forces `A n α = 1 - 2 * α / M n` to be nonnegative. -/
lemma alpha_le_half_M (hn : 2 ≤ n) (hfeas : c n α ^ 2 ≤ A n α) : α ≤ M n / 2 := by
  have hM : 0 < M n := M_pos hn
  have hA : 0 ≤ A n α := A_nonneg hfeas
  rw [A] at hA
  have h : 2 * α / M n ≤ 1 := by linarith
  rw [div_le_one hM] at h
  linarith

/-- Under the feasibility inequality `c n α ^ 2 ≤ A n α`, the completed-square
expression for `Q n α t` is nonnegative for every real `t`. -/
lemma Q_nonneg (hfeas : c n α ^ 2 ≤ A n α) (t : ℝ) : 0 ≤ Q n α t := by
  rw [Q_eq_normalizedQuadratic]
  exact Real.normalizedQuadratic_nonneg hfeas t

/-- For `2 ≤ n` and `0 ≤ α`, the normalized quadratic at `t = 1` equals
`α / (3 + α)`. -/
lemma Q_one (hn : 2 ≤ n) (hα : 0 ≤ α) : Q n α 1 = α / (3 + α) := by
  have hM : M n ≠ 0 := (M_pos hn).ne'
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  simp only [Q, c, A]
  field_simp
  ring

/-- For `2 ≤ n`, `0 ≤ α`, and `0 ≤ c n α`, the quadratic `Q n α t` is at most
`1` on `[0, 1]`. The bound at `t = 1` gives `A n α ≤ 2 * c n α`. In the factorization
`Q n α t - 1 = t * (A n α * t - 2 * c n α)`, the term `A n α * t` is bounded by
`A n α` when `A n α ≥ 0` and by zero when `A n α ≤ 0`. -/
lemma Q_le_one (hn : 2 ≤ n) (hα : 0 ≤ α) (hc : 0 ≤ c n α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Q n α t ≤ 1 := by
  have hB : Q n α 1 ≤ 1 := by
    rw [Q_one hn hα, div_le_one (three_add_pos hα)]
    linarith
  rw [Q_eq_normalizedQuadratic] at hB ⊢
  exact Real.normalizedQuadratic_le_one hc hB ht0 ht1

/-- If `2 ≤ n` and `0 ≤ α ≤ M n / 2`, then `c n α` is positive. The
half-degree bound gives `c n α ≥ (1 - α / (3 + α)) / 2 > 0`. -/
lemma c_pos_of_le_half_M (hn : 2 ≤ n) (hα : 0 ≤ α) (hhalf : α ≤ M n / 2) : 0 < c n α := by
  have hM : 0 < M n := M_pos hn
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have h1 : α / M n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    linarith
  have h2 : α / (2 * (3 + α)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [c]
  linarith

/-- For `2 ≤ n` and `α = M n * (1 - a ^ 2) / 2`, the endpoint value `β(1) = 1 - 2ax + a²`
recovers the coefficient `a * x` as `1 - β(1) / 2 - α / M n`. -/
lemma mul_eq_one_sub_beta_half {n : ℕ} {a x α : ℝ} (hn : 2 ≤ n)
    (hα : α = M n * (1 - a ^ 2) / 2) :
    a * x = 1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1 / 2 - α / M n := by
  have hM : M n ≠ 0 := (M_pos hn).ne'
  simp only [Real.normalizedQuadratic_one, hα]
  field_simp
  ring

/-- For `2 ≤ n` and positive `α = M n * (1 - a ^ 2) / 2`, an endpoint value at most
`α / (3 + α)` gives `c n α ≤ a * x`. Substituting the upper bound lowers the coefficient. -/
lemma c_le_mul {n : ℕ} {a x α : ℝ} (hn : 2 ≤ n) (hα : α = M n * (1 - a ^ 2) / 2)
    (hα0 : 0 < α) (hbeta : Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α)) :
    c n α ≤ a * x := by
  rw [mul_eq_one_sub_beta_half hn hα]
  simp only [c]
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα0.le
  have : α / (2 * (3 + α)) = (α / (3 + α)) / 2 := by field_simp
  rw [this]
  linarith

/-- For `2 ≤ n`, `x ^ 2 ≤ 1`, and positive `α = M n * (1 - a ^ 2) / 2`, an endpoint
value at most `α / (3 + α)` ensures feasibility `c n α ^ 2 ≤ A n α`.
Indeed `0 < c n α ≤ a * x` and `(a * x) ^ 2 ≤ a ^ 2 = A n α`. -/
lemma feasible_of_beta {n : ℕ} {a x α : ℝ} (hn : 2 ≤ n) (hx : x ^ 2 ≤ 1)
    (hα : α = M n * (1 - a ^ 2) / 2) (hα0 : 0 < α)
    (hbeta : Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α)) : c n α ^ 2 ≤ A n α := by
  have hcpos : 0 < c n α := c_pos_of_le_half_M hn hα0.le (alpha_le_half hn hα)
  have hcle : c n α ≤ a * x := c_le_mul hn hα hα0 hbeta
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hsq : c n α ^ 2 ≤ (a * x) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hcle hcle hcpos.le (hcpos.le.trans hcle)
  rw [A_eq_sq hn hα]
  exact hsq.trans hfeas

/-- For `2 ≤ n` and `0 ≤ α`, the coefficient `c n α` is at most one. If it is also
positive, the zero `1 / c n α` of the chord lies at or beyond `1`. -/
lemma c_le_one (hn : 2 ≤ n) (hα : 0 ≤ α) : c n α ≤ 1 := by
  have hM : 0 < M n := M_pos hn
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  simp only [c]
  have h1 : 0 ≤ α / M n := by positivity
  have h2 : 0 ≤ α / (2 * (3 + α)) := by positivity
  linarith

/-- For `101 ≤ n` and `0 ≤ α ≤ 17`, the coefficient `c n α` is at least
`81 / 200` and hence positive. -/
lemma c_ge_of_large (hn : 101 ≤ n) (hα : 0 ≤ α) (hα' : α ≤ 17) : 81 / 200 ≤ c n α := by
  have hM : (100 : ℝ) ≤ M n := by
    have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [M]
    linarith
  have hM0 : (0 : ℝ) < M n := by linarith
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  simp only [c]
  have h1 : α / M n ≤ 17 / 100 := by
    rw [div_le_iff₀ hM0]
    nlinarith
  have h2 : α / (2 * (3 + α)) ≤ 17 / 40 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (3 + α))]
    nlinarith
  linarith

/-- For every degree `n` and parameter `α`, the integrand `t ↦ t ^ 3 * Q n α t ^ e`
is continuous on ℝ when `e` is nonnegative, hence interval integrable. -/
lemma continuous_rpow_integrand (n : ℕ) (α : ℝ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ 3 * Q n α t ^ e := by
  simpa only [Q_eq_normalizedQuadratic] using
    Real.continuous_pow_mul_normalizedQuadratic_rpow (c n α) (A n α) 3 he

/-- For `2 ≤ n` and `0 ≤ α`, an upper bound `J` on the interval integral
in `R n α` gives the corresponding upper bound on `R n α` by multiplication with
the nonnegative integral coefficient. -/
lemma R_le_of_integral_le (hn : 2 ≤ n) (hα : 0 ≤ α) {J : ℝ}
    (hJ : (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2)) ≤ J) :
    R n α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α)) +
      A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) * J := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoef : 0 ≤ A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
      (M_pos hn).le) hn2) (by linarith)
  rw [R]
  have := mul_le_mul_of_nonneg_left hJ hcoef
  linarith

/-- The real degree shift `M n = (n : ℝ) - 1` is order preserving. -/
lemma M_mono {m n : ℕ} (h : m ≤ n) : M m ≤ M n := by
  simp only [M]
  have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

/-- `A` increases with `n`: raising the degree moves `a²` towards `1`. -/
lemma A_mono {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) (hα : 0 ≤ α) : A m α ≤ A n α := by
  have hMm : 0 < M m := M_pos hm
  simp only [A]
  have : 2 * α / M n ≤ 2 * α / M m :=
    div_le_div_of_nonneg_left (by linarith) hMm (M_mono h)
  linarith

/-- For `2 ≤ n` and `0 ≤ α`, the change in `Q n α t` from increasing the degree by one
is exactly the negative of `(2 * α / (n * (n - 1))) * t * (1 - t)` for every real `t`. -/
lemma Q_succ_sub (n : ℕ) (hn : 2 ≤ n) (hα : 0 ≤ α) (t : ℝ) :
    Q (n + 1) α t = Q n α t - (2 * α / ((n : ℝ) * ((n : ℝ) - 1))) * t * (1 - t) := by
  have h1 : ((n : ℝ) - 1) ≠ 0 := by
    have := M_pos hn; simp only [M] at this; linarith
  have h2 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  have hM1 : M (n + 1) = (n : ℝ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    ring
  have hMn : M n = (n : ℝ) - 1 := by simp only [M]
  simp only [Q, c, A, hM1, hMn]
  field_simp [h1, h2, h3]
  ring

/-- For nonnegative `α` and `t ∈ [0, 1]`, the normalized quadratic `Q n α t`
decreases as the degree increases from `m ≥ 2` to `n ≥ m`. -/
lemma Q_anti {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) (hα : 0 ≤ α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Q n α t ≤ Q m α t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn : m ≤ n := by omega
      have hn2 : 2 ≤ n := le_trans hm hmn
      have hstep : Q (n + 1) α t ≤ Q n α t := by
        rw [Q_succ_sub n hn2 hα t]
        have hnn : (0 : ℝ) ≤ 2 * α / ((n : ℝ) * ((n : ℝ) - 1)) := by
          have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have := M_pos hn2; simp only [M] at this; linarith
          have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h2 : (0 : ℝ) < (n : ℝ) := by linarith
          exact div_nonneg (by linarith) (mul_nonneg h2.le h1.le)
        exact sub_le_self _ (mul_nonneg (mul_nonneg hnn ht0) (sub_nonneg.mpr ht1))
      exact le_trans hstep (ih hmn)
    · have : m = n + 1 := by omega
      subst this
      exact le_rfl

/-- The real-power moment on `[0, 1]` decreases from degree `m ≥ 5` to degree `n ≥ m`
for nonnegative `α`, given `0 ≤ c m α` and feasibility at `n`. The quadratic decreases
and the exponent increases with degree. Feasibility at `n` gives nonnegativity of both
quadratics by degree antitonicity, and `0 ≤ c m α` bounds `Q m α` above by one. -/
theorem integral_anti {m n : ℕ} (hm : 5 ≤ m) (h : m ≤ n) (hα : 0 ≤ α)
    (hcm : 0 ≤ c m α) (hfn : c n α ^ 2 ≤ A n α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2))
      ≤ ∫ t in (0 : ℝ)..1, t ^ 3 * Q m α t ^ (((m : ℝ) - 4) / 2) := by
  have hm2 : 2 ≤ m := by omega
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  have hem : (0 : ℝ) ≤ ((m : ℝ) - 4) / 2 := by linarith
  have hen : (0 : ℝ) ≤ ((n : ℝ) - 4) / 2 := by linarith
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_rpow_integrand n α hen).intervalIntegrable _ _)
    ((continuous_rpow_integrand m α hem).intervalIntegrable _ _) ?_
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 3)
  have hQn : 0 ≤ Q n α t := Q_nonneg hfn t
  have hmono : Q n α t ≤ Q m α t := Q_anti hm2 h hα ht0 ht1
  -- nonnegativity at `m` comes free from monotonicity, so feasibility at `m` is not needed
  have hQm0 : 0 ≤ Q m α t := le_trans hQn hmono
  have hQm1 : Q m α t ≤ 1 := Q_le_one hm2 hα hcm ht0 ht1
  have hstep1 : Q n α t ^ (((n : ℝ) - 4) / 2) ≤ Q m α t ^ (((n : ℝ) - 4) / 2) :=
    Real.rpow_le_rpow hQn hmono hen
  have hstep2 : Q m α t ^ (((n : ℝ) - 4) / 2) ≤ Q m α t ^ (((m : ℝ) - 4) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hQm0 hQm1 hem (by linarith)
  exact hstep1.trans hstep2

/-- For `5 ≤ n₀ ≤ n ≤ n₁` and nonnegative `α`, bound `R n α` using the elementary
terms and moment at `n₀` and the prefactor at `n₁`. The sign condition `0 ≤ c n₀ α`
controls the upper bound on the quadratic at `n₀`. Feasibility at `n` gives
nonnegativity at `n₀` by `Q_anti`, since `Q n₀ ≥ Q n ≥ 0` on `[0, 1]`. -/
theorem R_le_batch {n₀ n n₁ : ℕ} (h0 : 5 ≤ n₀) (h1 : n₀ ≤ n) (h2 : n ≤ n₁) (hα : 0 ≤ α)
    (hc0 : 0 ≤ c n₀ α) (hfn : c n α ^ 2 ≤ A n α) :
    R n α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n₀) + 1 / (4 * M n₀ * (3 + α))
      + A n₁ α ^ 2 * n₁ * M n₁ * ((n₁ : ℝ) - 2) / (4 * (3 + α))
        * ∫ t in (0 : ℝ)..1, t ^ 3 * Q n₀ α t ^ (((n₀ : ℝ) - 4) / 2) := by
  have hn2 : 2 ≤ n := by omega
  have h02 : 2 ≤ n₀ := by omega
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hM0 : 0 < M n₀ := M_pos h02
  have hMn : 0 < M n := M_pos hn2
  have hMn1 : 0 < M n₁ := lt_of_lt_of_le hMn (M_mono h2)
  -- the elementary part decreases
  have hbase : 1 / (2 * M n) + 1 / (4 * M n * (3 + α))
      ≤ 1 / (2 * M n₀) + 1 / (4 * M n₀ * (3 + α)) := by
    have hMM : M n₀ ≤ M n := M_mono h1
    have e1 : 1 / (2 * M n) ≤ 1 / (2 * M n₀) := by
      apply one_div_le_one_div_of_le (by linarith); linarith
    have e2 : 1 / (4 * M n * (3 + α)) ≤ 1 / (4 * M n₀ * (3 + α)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM (by norm_num)) h3.le
    linarith
  -- the prefactor increases
  have hAn : 0 ≤ A n α := A_nonneg hfn
  have hApre : A n α ≤ A n₁ α := A_mono hn2 h2 hα
  have hnn1 : (n : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h2
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn12 : (2 : ℝ) ≤ (n₁ : ℝ) := le_trans hn2R hnn1
  have hA2 : A n α ^ 2 ≤ A n₁ α ^ 2 := by
    simpa only [pow_two] using mul_le_mul hApre hApre hAn (hAn.trans hApre)
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hMle : M n ≤ M n₁ := M_mono h2
  have hA1nn : (0 : ℝ) ≤ A n₁ α ^ 2 := sq_nonneg _
  have e1 : A n α ^ 2 * n ≤ A n₁ α ^ 2 * n₁ := mul_le_mul hA2 hnn1 hnn hA1nn
  have e2 : A n α ^ 2 * n * M n ≤ A n₁ α ^ 2 * n₁ * M n₁ :=
    mul_le_mul e1 hMle hMn.le (by positivity)
  have e3 : A n α ^ 2 * n * M n * ((n : ℝ) - 2) ≤ A n₁ α ^ 2 * n₁ * M n₁ * ((n₁ : ℝ) - 2) :=
    mul_le_mul e2 (by linarith) (by linarith) (by positivity)
  have hc : (0 : ℝ) < 4 * (3 + α) := by positivity
  have hpref : A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α))
      ≤ A n₁ α ^ 2 * n₁ * M n₁ * ((n₁ : ℝ) - 2) / (4 * (3 + α)) :=
    div_le_div_of_nonneg_right e3 hc.le
  -- the moment decreases
  have hI := integral_anti (m := n₀) (n := n) h0 h1 hα hc0 hfn
  have hInn : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    exact mul_nonneg (pow_nonneg hu.1 3) (Real.rpow_nonneg (Q_nonneg hfn u) _)
  have hprefnn : 0 ≤ A n₁ α ^ 2 * n₁ * M n₁ * ((n₁ : ℝ) - 2) / (4 * (3 + α)) := by
    have h4 : (0 : ℝ) ≤ (n₁ : ℝ) - 2 := by linarith
    have h5 : (0 : ℝ) ≤ M n₁ := hMn1.le
    positivity
  rw [R]
  have hweighted := mul_le_mul hpref hI hInn hprefnn
  linarith only [hbase, hweighted]

end Sendov.Classical
