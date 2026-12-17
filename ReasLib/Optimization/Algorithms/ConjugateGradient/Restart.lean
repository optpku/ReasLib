/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.LocalEstimates
public import ReasLib.Optimization.Algorithms.ConjugateGradient.Block

/-! # Quadratic convergence on restart windows

The proof combines finite termination for a fixed quadratic model with uniform
propagation of linearisation errors, avoiding nondegeneracy conditions on the small
residuals inside a window. See Sun and Yuan, Theorem 4.3.7, equation (4.3.42).
-/

open Filter Topology

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : E → E} {z x y d : E} {K B a : ℝ}

theorem LocalBounds.step_bounds (hx : LocalBounds F z K x) (hy : LocalBounds F z K y)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hdist : ‖y - z‖ ^ 2 ≤ B * ‖x - z‖ ^ 2)
    (hstep : y = x + a • d) (hd : ⟪F x, d⟫ = -‖F x‖ ^ 2) (hg : F x ≠ 0) :
    ‖F y‖ ≤ K * ((B + 1) * K) * ‖F x‖ ∧ |a| ≤ (B + 2) * K := by
  have hr : ‖y - z‖ ≤ (B + 1) * ‖x - z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine hdist.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  constructor
  · refine hy.upper.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr.trans
      (mul_le_mul_of_nonneg_left hx.lower (by positivity))) hk
  · have hgd := norm_le_of_descent hd
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (norm_pos_iff.mpr hg) hgd)
    have he : a • d = y - x := by rw [hstep, add_sub_cancel_left]
    rw [← Real.norm_eq_abs, ← norm_smul, he]
    calc
      _ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (B + 1) * ‖x - z‖ + ‖x - z‖ := by rw [norm_sub_rev z x]; exact add_le_add_left hr _
      _ = (B + 2) * ‖x - z‖ := by ring
      _ ≤ (B + 2) * (K * ‖d‖) := by
        exact mul_le_mul_of_nonneg_left
          (hx.lower.trans (mul_le_mul_of_nonneg_left hgd hk)) (by positivity)
      _ = _ := by ring

theorem LocalBounds.step_error (hx : LocalBounds F z K x) (hy : LocalBounds F z K y)
    {R : ℝ} (hk : 0 ≤ K) (hxr : ‖x - z‖ ^ 2 ≤ R) (hyr : ‖y - z‖ ^ 2 ≤ R)
    (hstep : y = x + a • d) :
    ‖F y - (F x + a • fderiv ℝ F z d)‖ ≤ 2 * K * R := by
  have he : y - z = (x - z) + a • d := by rw [hstep]; abel
  have he' : F y - (F x + a • fderiv ℝ F z d) =
      (F y - fderiv ℝ F z (y - z)) - (F x - fderiv ℝ F z (x - z)) := by
    rw [he, map_add, map_smul]
    abel
  rw [he']
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (hy.error.trans (mul_le_mul_of_nonneg_left hyr hk))
    (hx.error.trans (mul_le_mul_of_nonneg_left hxr hk))).trans_eq ?_
  ring

variable {q m L : ℝ} {n : ℕ} {X D : ℕ → E} {α : ℕ → ℝ}

/-- Turn exact line-search data in the convergence neighbourhood into a block estimate. -/
theorem block_of_localBounds
    (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hL : K * ((B + 1) * K) ≤ L) (hL' : (B + 2) * K ≤ L)
    (hstart : D 0 = -F (X 0)) (hlocal : ∀ i ≤ n, LocalBounds F z K (X i))
    (hstep : ∀ i < n, X (i + 1) = X i + α i • D i)
    (hort : ∀ i < n, ⟪F (X (i + 1)), D i⟫ = 0)
    (hdir : ∀ i, i + 1 < n → D (i + 1) = direction q (F (X i)) (D i) (F (X (i + 1))))
    (hnz : ∀ i < n, F (X i) ≠ 0)
    (hmon : ∀ i j, i ≤ j → ‖X j - z‖ ^ 2 ≤ B * ‖X i - z‖ ^ 2) :
    Block (fderiv ℝ F z) q L (2 * K * (B * ‖X 0 - z‖ ^ 2)) n (F ∘ X) D α := by
  have hd (i : ℕ) (hi : i < n) : ⟪F (X i), D i⟫ = -‖F (X i)‖ ^ 2 := by
    cases i with
    | zero => rw [hstart, inner_neg_right, real_inner_self_eq_norm_sq]
    | succ i =>
      rw [hdir i hi, direction, inner_add_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hort i (by omega), mul_zero, add_zero]
  have haux (i : ℕ) (hi : i < n) :=
    (hlocal i hi.le).step_bounds (hlocal (i + 1) hi) hk hb
      (hmon i (i + 1) (by omega)) (hstep i hi) (hd i hi) (hnz i hi)
  exact ⟨hstart, hort, hdir,
    fun i hi => (haux i hi).1.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    fun i hi => (haux i hi).2.trans hL', fun i hi =>
      (hlocal i hi.le).step_error (hlocal (i + 1) hi) hk
        (hmon 0 i (Nat.zero_le i)) (hmon 0 (i + 1) (Nat.zero_le _)) (hstep i hi)⟩

/-- The first n steps after a restart give a quadratic error bound at a regular root.
The hypotheses on the generated sequence include bounded growth of squared distances,
as follows from monotone values and two-sided quadratic growth of the objective. -/
theorem restart_quadratic [Module.Finite ℝ E] {r : ℕ}
    (hn : Module.finrank ℝ E ≤ n) (hr : 0 < r) (hq : |q| ≤ 1)
    (hF : ContDiffAt ℝ 2 F z) (hz : F z = 0) (hm : 0 < m)
    (hp : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ F z v, v⟫)
    (hs : ∀ u v, ⟪fderiv ℝ F z u, v⟫ = ⟪u, fderiv ℝ F z v⟫)
    (hb : 0 ≤ B) (hmon : ∀ i j, i ≤ j → ‖X j - z‖ ^ 2 ≤ B * ‖X i - z‖ ^ 2)
    (ht : Tendsto X atTop (𝓝 z)) (hnz : ∀ i, F (X i) ≠ 0)
    (hstep : ∀ i, X (i + 1) = X i + α i • D i)
    (hort : ∀ i, ⟪F (X (i + 1)), D i⟫ = 0)
    (hstart : ∀ k, D (k * r) = -F (X (k * r)))
    (hdir : ∀ k i, i + 1 < n → D (k * r + (i + 1)) =
      direction q (F (X (k * r + i))) (D (k * r + i)) (F (X (k * r + (i + 1))))) :
    (fun k => X (k * r + n) - z) =O[atTop] (fun k => dist (X (k * r)) z ^ 2) := by
  obtain ⟨K, hk, hloc⟩ := exists_localBounds hF hz hm hp
  let L := max (max (1 / m) (1 + ‖fderiv ℝ F z‖ / m)) (max (K * ((B + 1) * K)) ((B + 2) * K))
  obtain ⟨C, _hc, h⟩ := exists_endpoint_bound hm hp hs hq
    (show 1 / m ≤ L from le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) hn
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 (ht.eventually hloc)
  refine Asymptotics.IsBigO.of_bound (K * C * (2 * K * B)) ?_
  filter_upwards [eventually_ge_atTop k₀] with k hk₀
  have hlocal (i : ℕ) (_ : i ≤ n) : LocalBounds F z K (X (k * r + i)) :=
    h₀ _ (hk₀.trans ((Nat.le_mul_of_pos_right k hr).trans (Nat.le_add_right _ i)))
  have b := block_of_localBounds (X := fun i => X (k * r + i))
    (D := fun i => D (k * r + i)) (α := fun i => α (k * r + i)) hk hb
    (show K * ((B + 1) * K) ≤ L from le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) (hstart k) hlocal
    (fun i _ => by simpa only [Nat.add_assoc] using hstep (k * r + i))
    (fun i _ => by simpa only [Nat.add_assoc] using hort (k * r + i)) (hdir k)
    (fun i _ => hnz _) (fun i j hij => hmon _ _ (Nat.add_le_add_left hij _))
  have hend := h (by positivity) b
  refine (hlocal n le_rfl).lower.trans ((mul_le_mul_of_nonneg_left hend hk).trans_eq ?_)
  simp only [dist_eq_norm, Real.norm_eq_abs, abs_pow, abs_norm, add_zero]
  ring

end NonlinearCG

end
