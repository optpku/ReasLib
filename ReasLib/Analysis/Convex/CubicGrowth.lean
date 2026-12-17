/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth at the minimum of an affine function plus a cubic penalty

At a minimizer the linear term cancels the first variation of the penalty.
The remaining term dominates half the cubed displacement. For short or
outward steps it dominates the entire cubed displacement.
-/

public section

namespace CubicGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scalar_bound {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (ht : z ≤ a + b) :
    z ^ 3 ≤ (b - a) ^ 2 * (2 * b + a) + 3 * a * z ^ 2 := by
  rcases le_total z (3 * a) with h | h
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z),
      show 0 ≤ (b - a) ^ 2 * (2 * b + a) by positivity]
  have hd : 0 ≤ b - a := by linarith
  have h₁ : (z - 3 * a) * z ^ 2 ≤ (b - 2 * a) * (a + b) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hz ht _) (sq_nonneg _) (by linarith)
  linarith only [h₁, pow_nonneg hd 3, pow_nonneg ha 3]

private theorem remainder (u d : E) :
    2 * (‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d) =
      (‖u + d‖ - ‖u‖) ^ 2 * (2 * ‖u + d‖ + ‖u‖) + 3 * ‖u‖ * ‖d‖ ^ 2 := by
  linarith only [congrArg (fun x => ‖u‖ * x) (norm_add_sq_real u d)]

/-- A cubic power leaves at least half the cubed step after linearization. -/
theorem half (u d : E) :
    ‖d‖ ^ 3 / 2 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  have ht : ‖d‖ ≤ ‖u‖ + ‖u + d‖ := by
    simpa using norm_add_le (-u) (u + d)
  linarith only [remainder u d, scalar_bound (norm_nonneg u)
    (norm_nonneg (u + d)) (norm_nonneg d) ht]

/-- A short step or a nonnegative radial component gives twice the guarantee. -/
theorem full (u d : E) (h : 2 * ‖d‖ ≤ 3 * ‖u‖ ∨ 0 ≤ inner ℝ u d) :
    ‖d‖ ^ 3 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  by_cases hs : 2 * ‖d‖ ≤ 3 * ‖u‖
  · linarith only [remainder u d, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖d‖),
      show 0 ≤ (‖u + d‖ - ‖u‖) ^ 2 * (2 * ‖u + d‖ + ‖u‖) by positivity]
  have hdu : 0 ≤ ‖d‖ - ‖u‖ := by linarith [norm_nonneg u]
  have hdu' : 0 ≤ 3 * ‖d‖ - 2 * ‖u‖ := by linarith [norm_nonneg u]
  have ht : 0 ≤ (‖u + d‖ - ‖d‖) ^ 2 * (2 * ‖u + d‖ + ‖d‖) := by positivity
  linarith only [ht, congrArg (fun x => ‖d‖ * x) (norm_add_sq_real u d),
    mul_nonneg hdu (h.resolve_left hs), mul_nonneg hdu' (sq_nonneg ‖u‖)]

/-- First variation at a minimizer along the segment to an arbitrary point. -/
theorem difference {l : E →ᵃ[ℝ] ℝ} {c : ℝ} {o v : E}
    (hv : IsMinOn (fun x => l x + c * ‖x - o‖ ^ 3) Set.univ v) (w : E) :
    l w + c * ‖w - o‖ ^ 3 - (l v + c * ‖v - o‖ ^ 3) =
      c * (‖v - o + (w - v)‖ ^ 3 - ‖v - o‖ ^ 3 - 3 * ‖v - o‖ * inner ℝ (v - o) (w - v)) := by
  let d := w - v
  let u := v - o
  let g (t : ℝ) := l v + t * (l w - l v) + c * ‖u + t • d‖ ^ 3
  have hg (t : ℝ) : g t = l (t • d + v) + c * ‖t • d + v - o‖ ^ 3 := by
    have hl : l (t • d + v) = t * (l w - l v) + l v := by
      have he : l.linear d = l w - l v := l.linearMap_vsub w v
      change l (t • d +ᵥ v) = _
      rw [l.map_vadd, map_smul, he]
      rfl
    rw [hl, add_comm (t * _), add_sub_assoc, add_comm (t • d)]
  have hmin : IsLocalMin g 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro t _
    change g 0 ≤ g t
    rw [hg, hg, zero_smul, zero_add]
    exact hv (Set.mem_univ _)
  have hd : HasDerivAt (fun t : ℝ => u + t • d) d 0 := by
    simpa using (HasDerivAt.const_add u ((hasDerivAt_id (0 : ℝ)).smul_const d))
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ (3 : ℝ))
      ((3 * ‖u‖) • innerSL ℝ u) (u + (0 : ℝ) • d) := by
    simpa [show (3 : ℝ) - 2 = 1 by norm_num] using
      (hasFDerivAt_norm_rpow u (p := (3 : ℝ)) (by norm_num))
  have hc : HasDerivAt (fun t : ℝ => ‖u + t • d‖ ^ (3 : ℕ))
      (3 * ‖u‖ * inner ℝ u d) 0 := by
    simpa [Function.comp, innerSL_apply_apply, Real.rpow_ofNat] using!
      hn.comp_hasDerivAt (x := (0 : ℝ)) hd
  have he : HasDerivAt g (l w - l v + c * (3 * ‖u‖ * inner ℝ u d)) 0 := by
    simpa [g] using! ((HasDerivAt.const_add (l v) ((hasDerivAt_id (0 : ℝ)).mul_const
      (l w - l v))).add (hc.const_mul c))
  have heq := hmin.hasDerivAt_eq_zero he
  dsimp [u, d] at heq
  rw [show v - o + (w - v) = w - o by abel]
  linarith only [heq]

end CubicGrowth
