/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic estimating sequences

For an affine function plus a squared norm, displacement from a minimizer
costs exactly half the squared distance. Completing a square absorbs a
linear tilt with no loss in the coefficient.
-/

public section

namespace AcceleratedCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact quadratic growth above a global minimum. -/
theorem quadratic_growth {l : E →ᵃ[ℝ] ℝ} {o v : E}
    (h : IsMinOn (fun z => l z + 1 / 2 * ‖z - o‖ ^ 2) Set.univ v) (w : E) :
    l w + 1 / 2 * ‖w - o‖ ^ 2 = l v + 1 / 2 * ‖v - o‖ ^ 2 + 1 / 2 * ‖w - v‖ ^ 2 := by
  let a := l w - l v + inner ℝ (v - o) (w - v)
  let b := ‖w - v‖ ^ 2 / 2
  let p (t : ℝ) := a * t + b * t * t
  have he (t : ℝ) : l (t • (w - v) + v) + 1 / 2 * ‖t • (w - v) + v - o‖ ^ 2 =
      l v + 1 / 2 * ‖v - o‖ ^ 2 + p t := by
    have hl : l (t • (w - v) + v) = t * (l w - l v) + l v := by
      have hh : l.linear (w - v) = l w - l v := l.linearMap_vsub w v
      change l (t • (w - v) +ᵥ v) = _
      rw [l.map_vadd, map_smul, hh]
      rfl
    rw [hl, add_sub_assoc, add_comm (t • (w - v)), norm_add_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    unfold p a b
    ring
  have hmin : IsLocalMin p 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro t _
    change p 0 ≤ p t
    have hm : l v + 1 / 2 * ‖v - o‖ ^ 2 ≤
        l (t • (w - v) + v) + 1 / 2 * ‖t • (w - v) + v - o‖ ^ 2 :=
      h (Set.mem_univ _)
    rw [he] at hm
    simpa [p] using hm
  have hd : HasDerivAt p a 0 := by
    have hi := hasDerivAt_id (0 : ℝ)
    simpa [p] using! ((hi.const_mul a).add ((hi.const_mul b).mul hi))
  have ha := hmin.hasDerivAt_eq_zero hd
  simpa [p, ha, b, div_eq_mul_inv, mul_comm] using he 1

/-- The negative quadratic term from a linear tilt is absorbed by the step pairing. -/
theorem absorb {a A M ρ P C : ℝ} {g d : E}
    (hA : 0 ≤ A) (ha : a ^ 2 = 2 * A / (M * ρ))
    (hp : 1 / (M * ρ) * ‖g‖ ^ 2 + C ≤ P) :
    A * C ≤ A * P + 1 / 2 * ‖d‖ ^ 2 + a * inner ℝ g d := by
  have hs := sq_nonneg ‖a • g + d‖
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, ha] at hs
  simp only [div_eq_mul_inv] at hs hp
  linarith only [hs, mul_le_mul_of_nonneg_left hp hA]

end AcceleratedCubic
