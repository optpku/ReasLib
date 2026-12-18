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
The sharp constant is `2 - √2` times the cubed displacement. For short
steps, or when the final radius dominates the step, the constant is one.
-/

public section

namespace CubicGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem remainder (u d : E) :
    2 * (‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d) =
      (‖u + d‖ - ‖u‖) ^ 2 * (2 * ‖u + d‖ + ‖u‖) + 3 * ‖u‖ * ‖d‖ ^ 2 := by
  linarith only [congrArg (fun x => ‖u‖ * x) (norm_add_sq_real u d)]


/-- Optimal dimension-free modulus for the cubic power. -/
@[expose] noncomputable def modulus : ℝ := 2 - Real.sqrt 2

theorem half_le_modulus : 1 / 2 ≤ modulus := by
  unfold modulus
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem modulus_pos : 0 < modulus :=
  lt_of_lt_of_le (by norm_num) half_le_modulus

theorem modulus_le : modulus ≤ 3 / 4 := by
  unfold modulus
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem opposite (a z : ℝ) :
    (z - 2*a)^2 * (2*(z-a) + a) + 3*a*z^2 - 2*modulus*z^3 =
      4 * ((1 + Real.sqrt 2)*z - a) * (a - (1 - Real.sqrt 2/2)*z)^2 := by
  unfold modulus
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith only [congrArg (fun x : ℝ => x * a * z^2) h,
    congrArg (fun x : ℝ => x * z^3) h,
    congrArg (fun x : ℝ => x * Real.sqrt 2 * z^3) h]

theorem sharp (u d : E) :
    modulus * ‖d‖ ^ 3 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  have h := remainder u d
  rcases le_total ‖d‖ (2 * ‖u‖) with hd|hd
  · linarith only [h, mul_le_mul_of_nonneg_right hd (sq_nonneg ‖d‖),
      mul_le_mul_of_nonneg_right modulus_le (pow_nonneg (norm_nonneg d) 3),
      show 0 ≤ (‖u + d‖ - ‖u‖)^2 * (2 * ‖u + d‖ + ‖u‖) by positivity]
  have ht : ‖d‖ ≤ ‖u‖ + ‖u + d‖ := by simpa using norm_add_le (-u) (u + d)
  have h₁ : (‖d‖ - 2 * ‖u‖)^2 * (2 * (‖d‖ - ‖u‖) + ‖u‖) ≤
      (‖u + d‖ - ‖u‖)^2 * (2 * ‖u + d‖ + ‖u‖) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (by linarith) (by linarith [norm_nonneg u]) (sq_nonneg _)
  have h₂ : 0 ≤ (1 + Real.sqrt 2)*‖d‖ - ‖u‖ := by
    linarith [norm_nonneg u, show 0 ≤ Real.sqrt 2 * ‖d‖ by positivity]
  linarith only [h, h₁, opposite ‖u‖ ‖d‖,
    mul_nonneg h₂ (sq_nonneg (‖u‖ - (1 - Real.sqrt 2/2)*‖d‖))]

/-- A unit displacement on the real line attains equality. -/
theorem sharp_attained :
    ∃ u d : ℝ, ‖d‖ = 1 ∧ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d = modulus := by
  let a := 1 - Real.sqrt 2/2
  have ha : 0 ≤ a := by unfold a; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : a ≤ 1 := by unfold a; linarith [Real.sqrt_nonneg 2]
  refine ⟨a, -1, by simp, ?_⟩
  have ht := remainder a (-1)
  have hu := opposite a 1
  rw [show a - (1 - Real.sqrt 2/2) * 1 = 0 by unfold a; ring] at hu
  have he : ‖a + -1‖ = 1-a := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [he, Real.norm_of_nonneg ha, norm_neg, norm_one] at ht
  rw [he, Real.norm_of_nonneg ha]
  linarith only [ht, hu]

/-- A cubic power leaves at least half the cubed step after linearization. -/
theorem half (u d : E) :
    ‖d‖ ^ 3 / 2 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  linarith only [sharp u d, mul_le_mul_of_nonneg_right half_le_modulus (pow_nonneg (norm_nonneg d) 3)]

/-- A large final radius gives the full coefficient even for some inward steps. -/
theorem full_of_radius (u d : E) (h : 2 * ‖d‖ ≤ 3 * ‖u‖ ∨ ‖d‖ ≤ ‖u + d‖) :
    ‖d‖ ^ 3 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  by_cases hs : 2 * ‖d‖ ≤ 3 * ‖u‖
  · linarith only [remainder u d, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖d‖),
      show 0 ≤ (‖u + d‖ - ‖u‖) ^ 2 * (2 * ‖u + d‖ + ‖u‖) by positivity]
  have hp : 0 ≤ ‖d‖ - ‖u‖ := by linarith [norm_nonneg u]
  have ht : 0 ≤ (‖u + d‖ - ‖d‖) ^ 2 * (2 * ‖u + d‖ + ‖d‖) := by positivity
  have hd : 0 ≤ ‖u + d‖^2 - ‖d‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h.resolve_left hs) 2)
  linarith only [remainder u d, ht, mul_nonneg hp hd, pow_nonneg (norm_nonneg u) 3]

/-- A short step or a nonnegative radial component gives the full coefficient. -/
theorem full (u d : E) (h : 2 * ‖d‖ ≤ 3 * ‖u‖ ∨ 0 ≤ inner ℝ u d) :
    ‖d‖ ^ 3 ≤ ‖u + d‖ ^ 3 - ‖u‖ ^ 3 - 3 * ‖u‖ * inner ℝ u d := by
  apply full_of_radius u d
  refine h.imp_right fun hu => le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith only [norm_add_sq_real u d, hu, sq_nonneg ‖u‖]


/-- The cubic Bregman remainder relative to a common center. -/
@[expose] noncomputable def remainderAt (o v w : E) : ℝ :=
  ‖w-o‖^3 - ‖v-o‖^3 - 3 * ‖v-o‖ * inner ℝ (v-o) (w-v)

theorem modulus_lower (o v w : E) : modulus * ‖w-v‖^3 ≤ remainderAt o v w := by
  have h := sharp (v-o) (w-v)
  rw [add_comm (v-o), sub_add_sub_cancel] at h
  exact h

theorem modulus_lower_rat : 117 / 200 ≤ modulus := by
  unfold modulus
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]


/-- For a coefficient just above the modulus the additional term can
be taken proportional to the final radius cubed. -/
theorem charge_final_radius (o v w : E) :
    30 / 49 * ‖w - v‖^3 ≤ remainderAt o v w + 2 / 25 * ‖w - o‖^3 := by
  let a := ‖v-o‖
  let b := ‖w-o‖
  let d := ‖w-v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have ht : d ≤ a + b := by simpa [a,b,d,norm_sub_rev v o,add_comm] using
    norm_sub_le_norm_sub_add_norm_sub w o v
  have he : 2 * remainderAt o v w = (b-a)^2*(2*b+a) + 3*a*d^2 := by
    have h := remainder (v-o) (w-v)
    rw [add_comm (v-o), sub_add_sub_cancel] at h
    exact h
  change 30 / 49 * d^3 ≤ remainderAt o v w + 2 / 25 * b^3
  rcases le_total (30 / 49 * d) (3 / 2 * a) with h|h
  · linarith only [he, mul_le_mul_of_nonneg_right h (sq_nonneg d),
      show 0 ≤ (b-a)^2*(2*b+a) by positivity, pow_nonneg hb 3]
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd ht 2) (sub_nonneg.mpr h)
  have hj := mul_le_mul_of_nonneg_right ht (sq_nonneg (a+b))
  have hp : 0 ≤ (a - 15/34*b)^2*(a + 117/68*b) := by positivity
  linarith only [he,hi,hj,hp,pow_nonneg hb 3]

private theorem radius_cap {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : d ≤ a+b) (he : 2*r = (b-a)^2*(2*b+a) + 3*a*d^2)
    (hc : r ≤ 11 / 9 * b^3 + 2 / 25 * a^3) : d ≤ 63/50 * b := by
  by_contra! h
  have hp : 0 < d := lt_of_le_of_lt (by positivity) h
  have hu : 13/50 * b < a := by linarith
  have hi := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)) (show 0 < a by linarith)
  linarith only [he,hc,hi,mul_le_mul_of_nonneg_right hu.le (sq_nonneg b),
    pow_nonneg hb 3, pow_nonneg ha 3]

private theorem within_radius {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hd' : d ≤ b) (he : 2*r = (b-a)^2*(2*b+a) + 3*a*d^2) :
    21/32 * d^3 + 2/25 * a^3 ≤ r + 1/9 * b^3 := by
  rcases le_total (21/32*d) (3/2*a) with h|h
  · have hp : 0 ≤ (a-11/10*b)^2 * (a+22/10*b) := by positivity
    linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg d),hp,
      mul_nonneg ha (sq_nonneg b), pow_nonneg hb 3, pow_nonneg ha 3]
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) (sub_nonneg.mpr h)
  linarith only [he,hi,mul_le_mul_of_nonneg_right hd' (sq_nonneg b),
    pow_nonneg hb 3,pow_nonneg ha 3]

/-- A terminal comparison pays for both the previous radius term and
the increase of the weight ratio. -/
theorem charge_terminal (o v w : E)
    (hc : remainderAt o v w ≤ 11/9 * ‖w-o‖^3 + 2/25 * ‖v-o‖^3) :
    21/32 * ‖w-v‖^3 + 2/25 * ‖v-o‖^3 ≤ remainderAt o v w + 1/9 * ‖w-o‖^3 := by
  let a := ‖v-o‖
  let b := ‖w-o‖
  let d := ‖w-v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have ht : d ≤ a + b := by simpa [a,b,d,norm_sub_rev v o,add_comm] using
    norm_sub_le_norm_sub_add_norm_sub w o v
  have he : 2 * remainderAt o v w = (b-a)^2*(2*b+a) + 3*a*d^2 := by
    have h := remainder (v-o) (w-v)
    rw [add_comm (v-o), sub_add_sub_cancel] at h
    exact h
  change 21/32 * d^3 + 2/25 * a^3 ≤ remainderAt o v w + 1/9 * b^3
  rcases le_total d b with h|h
  · exact within_radius ha hb hd h he
  have hu := radius_cap ha hb ht he hc
  have hi := mul_le_mul_of_nonneg_right
    (show d-b ≤ a by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ hb h 2))
  have hp := sub_nonneg.mpr hu
  have hn := sub_nonneg.mpr h
  linarith only [he, hi, pow_nonneg hn 3, mul_nonneg hb (sq_nonneg (d-5/4*b)),
    mul_nonneg hp (sq_nonneg b),
    pow_nonneg ha 3, pow_nonneg hb 3]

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
