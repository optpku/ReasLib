/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Exact termination of the quadratic conjugate gradient recurrence

These statements use the gradient and direction as state. No inverse Hessian
or lower bound on the size of an individual nonzero residual is needed.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The choice q = 0 is Fletcher–Reeves, q = 1 is Polak–Ribière–Polyak. -/
@[expose] def coeff (q : ℝ) (g y : E) : ℝ :=
  ⟪y, y - q • g⟫ / ‖g‖ ^ 2

/-- The next direction given the current and next gradients. -/
@[expose] def direction (q : ℝ) (g d y : E) : E := -y + coeff q g y • d

/-- The exact quadratic step from state (g,d) with Hessian H. -/
@[expose] def step (H : E →L[ℝ] E) (g d : E) : ℝ := ‖g‖ ^ 2 / ⟪H d, d⟫

/-- A quadratic conjugate gradient trajectory. -/
structure Quadratic (H : E →L[ℝ] E) (q : ℝ) (g d : ℕ → E) : Prop where
  start : d 0 = -g 0
  grad (k : ℕ) : g (k + 1) = g k + step H (g k) (d k) • H (d k)
  dir (k : ℕ) : d (k + 1) = direction q (g k) (d k) (g (k + 1))

theorem exists_quadratic (H : E →L[ℝ] E) (q : ℝ) (v : E) :
    ∃ g d, Quadratic H q g d ∧ g 0 = v := by
  let F (p : E × E) : E × E :=
    let y := p.1 + step H p.1 p.2 • H p.2
    (y, direction q p.1 p.2 y)
  let z : ℕ → E × E := Nat.rec (v, -v) (fun _ p => F p)
  exact ⟨fun k => (z k).1, fun k => (z k).2, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩

variable {H : E →L[ℝ] E} {q m : ℝ} {g d : ℕ → E}

theorem norm_le_of_descent {u v : E} (h : ⟪u, v⟫ = -‖u‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have h1 := abs_real_inner_le_norm u v
  rw [h, abs_neg, abs_of_nonneg (sq_nonneg _), pow_two] at h1
  exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hu)

theorem step_mul_curvature (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    {u v : E} (h : ⟪u, v⟫ = -‖u‖ ^ 2) :
    step H u v * ⟪H v, v⟫ = ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu, step]
  have hpos := lt_of_lt_of_le (norm_pos_iff.mpr hu) (norm_le_of_descent h)
  exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by positivity) (hp v)))

namespace Quadratic

theorem descent (Q : Quadratic H q g d) (hm : 0 < m)
    (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫) (k : ℕ) :
    ⟪g k, d k⟫ = -‖g k‖ ^ 2 := by
  induction k with
  | zero => rw [Q.start, inner_neg_right, real_inner_self_eq_norm_sq]
  | succ k ih =>
    have horth : ⟪g (k + 1), d k⟫ = 0 := by
      rw [Q.grad, inner_add_left, real_inner_smul_left, ih,
        step_mul_curvature hm hp ih, neg_add_cancel]
    rw [Q.dir, direction, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth, mul_zero, add_zero]

theorem tail_zero (Q : Quadratic H q g d) {i j : ℕ} (hi : g i = 0) (hij : i ≤ j) :
    g j = 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => simp [Q.grad k, ih, step]

/-- Orthogonality of gradients and conjugacy of the successive directions. -/
theorem orthogonal (Q : Quadratic H q g d) (hm : 0 < m)
    (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫) (hH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    {k : ℕ} (hk : g k ≠ 0) :
    ∀ i < k, ⟪g k, d i⟫ = 0 ∧ ⟪g k, g i⟫ = 0 ∧ ⟪d k, H (d i)⟫ = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne (i : ℕ) (hi : i ≤ k) : g i ≠ 0 :=
      fun hz => hk (Q.tail_zero hz (Nat.le_succ_of_le hi))
    have hprev := ih (hne k le_rfl)
    have hd := Q.descent hm hp k
    have hstep := step_mul_curvature hm hp hd
    have hg (i : ℕ) (hi : i ≤ k) : ⟪g (k + 1), d i⟫ = 0 := by
      rw [Q.grad, inner_add_left, real_inner_smul_left]
      rcases hi.eq_or_lt with rfl | h
      · rw [hd, hstep, neg_add_cancel]
      · rw [(hprev i h).1, hH, (hprev i h).2.2, mul_zero, add_zero]
    have hgg (i : ℕ) (hi : i ≤ k) : ⟪g (k + 1), g i⟫ = 0 := by
      have h := hg i hi
      cases i with
      | zero =>
        rw [Q.start, inner_neg_right] at h
        exact neg_eq_zero.mp h
      | succ i =>
        rw [Q.dir, direction, inner_add_right, inner_neg_right, real_inner_smul_right,
          hg i (by omega), mul_zero, add_zero] at h
        exact neg_eq_zero.mp h
    intro i hi
    refine ⟨hg i (by omega), hgg i (by omega), ?_⟩
    have hit : step H (g i) (d i) ≠ 0 := by
      intro hz
      have h := step_mul_curvature hm hp (Q.descent hm hp i)
      rw [hz, zero_mul] at h
      exact hne i (by omega) (by simpa using h.symm)
    have he : step H (g i) (d i) * ⟪g (k + 1), H (d i)⟫ =
        ⟪g (k + 1), g (i + 1)⟫ := by
      rw [Q.grad i, inner_add_right, hgg i (by omega), zero_add, real_inner_smul_right]
    rw [Q.dir, direction, inner_add_left, inner_neg_left, real_inner_smul_left]
    apply mul_left_cancel₀ hit
    rw [mul_add, mul_neg, he, mul_zero]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with heq | hlt
    · subst i
      have hc : coeff q (g k) (g (k + 1)) * ‖g k‖ ^ 2 = ‖g (k + 1)‖ ^ 2 := by
        rw [coeff, inner_sub_right, real_inner_smul_right, hgg k le_rfl, mul_zero, sub_zero,
          real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (hne k le_rfl)))]
      rw [real_inner_self_eq_norm_sq, ← hH]
      linear_combination coeff q (g k) (g (k + 1)) * hstep + hc
    · rw [hgg (i + 1) hlt, (hprev i hlt).2.2]
      simp

/-- In dimension n every quadratic trajectory has zero residual after n iterations. -/
theorem terminates [Module.Finite ℝ E] (Q : Quadratic H q g d) (hm : 0 < m)
    (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫) (hH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    {n : ℕ} (hn : Module.finrank ℝ E ≤ n) : g n = 0 := by
  by_contra h
  have hz (i : Fin (n + 1)) : g i.val ≠ 0 :=
    fun he => h (Q.tail_zero he (by omega))
  have hlin : LinearIndependent ℝ (fun i : Fin (n + 1) => g i.val) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hz
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [real_inner_comm]
      exact (Q.orthogonal hm hp hH (hz j) i.val hlt).2.1
    · exact (Q.orthogonal hm hp hH (hz i) j.val hgt).2.1
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end Quadratic

end NonlinearCG

end
