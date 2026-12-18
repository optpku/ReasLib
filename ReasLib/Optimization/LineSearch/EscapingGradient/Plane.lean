/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.LineSearch.EscapingGradient.Profile
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An analytic objective with a unique global minimizer and strict coordinate minima -/

public section

noncomputable section

open Real

namespace LineSearch.EscapingGradient

abbrev E := EuclideanSpace ℝ (Fin 2)

@[expose] def pair (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

@[simp] lemma pair_zero (x y : ℝ) : pair x y 0 = x := rfl
@[simp] lemma pair_one (x y : ℝ) : pair x y 1 = y := rfl

/- Away from the search lines a nonnegative term places the unique
global minimizer at (1/2,1/2). The correction vanishes to first order
on the grid and hence leaves all search profiles unchanged. -/
def core (p : E) : ℝ := H (p 0) + H (p 1) + (p 0 - p 1 - 1/2)^2

def distanceSq (p : E) : ℝ := (p 0 - 1/2)^2 + (p 1 - 1/2)^2

def waveProd (p : E) : ℝ := sin (p 0 * π) * sin (p 1 * π)

def objective (p : E) : ℝ :=
  core p + (distanceSq p - core p) * waveProd p ^ 2

def minimizer : E := pair (1/2) (1/2)

lemma core_pos (p : E) : 0 < core p :=
  add_pos_of_pos_of_nonneg (add_pos (H_pos _) (H_pos _)) (sq_nonneg _)

lemma best : objective minimizer = 0 := by
  simp [objective, minimizer, distanceSq, waveProd, show (2:ℝ)⁻¹*π = π/2 by ring]

lemma strict_best (p : E) (hne : p ≠ minimizer) : 0 < objective p := by
  have hp : 0 < distanceSq p := by
    by_contra! h
    have h0 := sq_nonneg (p 0 - 1/2)
    have h1 := sq_nonneg (p 1 - 1/2)
    unfold distanceSq at h
    apply hne
    ext i
    fin_cases i
    · change p 0 = 1/2; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · change p 1 = 1/2; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hw : waveProd p ^ 2 ≤ 1 := by
    rw [waveProd, mul_pow]
    simpa using mul_le_mul (sin_sq_le_one (p 0 * π)) (sin_sq_le_one (p 1 * π))
      (sq_nonneg _) zero_le_one
  rw [objective]
  rcases le_total (core p) (distanceSq p) with h|h
  · exact add_pos_of_pos_of_nonneg (core_pos _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  · linarith [mul_le_mul_of_nonpos_left hw (sub_nonpos.mpr h)]

private def proj (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma core_smooth (r : WithTop ℕ∞) : ContDiff ℝ r core := by
  exact ((H_smooth r |>.comp (proj 0).contDiff).add
    ((H_smooth r).comp (proj 1).contDiff)).add
    ((((proj 0).contDiff.sub (proj 1).contDiff).sub contDiff_const).pow 2)

lemma distance_smooth (r : WithTop ℕ∞) : ContDiff ℝ r distanceSq := by
  exact (((proj 0).contDiff.sub contDiff_const).pow 2).add
    (((proj 1).contDiff.sub contDiff_const).pow 2)

lemma wave_smooth (r : WithTop ℕ∞) : ContDiff ℝ r waveProd := by
  exact (((proj 0).contDiff.mul contDiff_const).sin).mul
    (((proj 1).contDiff.mul contDiff_const).sin)

theorem smooth (r : WithTop ℕ∞) : ContDiff ℝ r objective :=
  (core_smooth r).add (((distance_smooth r).sub (core_smooth r)).mul ((wave_smooth r).pow 2))

lemma on_row (x : ℝ) (n : ℕ) : objective (pair x n) = H x + H n + (x-n-1/2)^2 := by
  simp [objective, core, waveProd, sin_nat_mul_pi]

lemma on_column (n : ℕ) (y : ℝ) : objective (pair n y) = H n + H y + (n-y-1/2)^2 := by
  simp [objective, core, waveProd, sin_nat_mul_pi]

lemma correction_flat (n l : ℕ) :
    HasFDerivAt (fun p => (distanceSq p - core p) * waveProd p ^ 2) (0 : E →L[ℝ] ℝ)
      (pair n l) := by
  have h := ((distance_smooth 1).sub (core_smooth 1)).differentiable one_ne_zero (pair n l)
  have hw := (wave_smooth 1).differentiable one_ne_zero (pair n l)
  have he : waveProd (pair n l) = 0 := by simp [waveProd, sin_nat_mul_pi]
  simpa [he, Pi.mul_def] using! h.hasFDerivAt.mul (hw.hasFDerivAt.pow 2)

lemma dot (p q : E) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

theorem grad_grid (n l : ℕ) :
    gradient objective (pair n l) = pair (2 * (n - (l:ℝ)) - 2) (2 * (l - (n:ℝ))) := by
  have h0 := (proj 0).hasFDerivAt (x := pair n l)
  have h1 := (proj 1).hasFDerivAt (x := pair n l)
  have d0 := (H_deriv n).comp_hasFDerivAt_of_eq (pair n l) h0 rfl
  have d1 := (H_deriv l).comp_hasFDerivAt_of_eq (pair n l) h1 rfl
  have hd := ((d0.add d1).add (((h0.sub h1).sub_const (1/2)).pow 2)).add (correction_flat n l)
  refine hd.hasGradientAt.gradient.trans ?_
  symm
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext q
  simp only [InnerProductSpace.toDual_apply_apply, dot, pair_zero, pair_one, add_zero,
    add_apply, sub_apply, smul_apply, smul_eq_mul]
  change _ = (-1) * q 0 + (-1) * q 1 +
    ((2 • ((n:ℝ) - l - 1/2) ^ (2-1:ℕ)) * (q 0 - q 1))
  norm_num
  ring

lemma horizontal (n : ℕ) {t : ℝ} (ht : t ≠ (n:ℝ) + 1) :
    objective (pair (n+1:ℕ) n) < objective (pair t n) := by
  have he : t - (↑(n+1:ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (by simpa using ht)
  have h := strict_min (n+1) he
  rw [add_sub_cancel] at h
  rw [on_row, on_row]
  push_cast at *
  linarith

lemma vertical (n : ℕ) {t : ℝ} (ht : t ≠ n) :
    objective (pair n n) < objective (pair n t) := by
  have h := strict_min n (sub_ne_zero.mpr ht)
  rw [add_sub_cancel] at h
  rw [on_column, on_column]
  linarith

end LineSearch.EscapingGradient
