/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting a linear measurement along a new orthogonal axis

The measurement at age zero is used to bound the current objective.
The other measurements describe its future relaxations. Each has
operator norm at most one, and consecutive ones differ by a bounded
factor. This lets a direction be used again after a fixed delay.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal component for a unit vector. -/
def across (u : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (innerₗ E u).smulRight u

theorem across_apply (u x : E) : across u x = x - ⟪u,x⟫ • u := rfl

theorem across_eq {u x : E} (hx : ⟪u,x⟫ = 0) : across u x = x := by
  rw [across_apply, hx, zero_smul, sub_zero]

/-- Keep only a fraction of the measurement along the newest axis. -/
def update (A : E →ₗ[ℝ] E) (u : E) (a : ℝ) : E →ₗ[ℝ] E :=
  A.comp (across u) + a • (innerₗ E u).smulRight u

theorem update_apply (A : E →ₗ[ℝ] E) (u : E) (a : ℝ) (x : E) :
    update A u a x = A (across u x) + (a * ⟪u,x⟫) • u := by
  rw [mul_smul]
  rfl

variable {u : E} (hu : ‖u‖ = 1)
include hu

theorem axis_split (x : E) : ‖across u x‖^2 + ⟪u,x⟫^2 = ‖x‖^2 := by
  rw [across_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x, norm_smul,
    hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem across_le (x : E) : ‖across u x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [axis_split hu x, sq_nonneg ⟪u,x⟫]

theorem along_zero (x : E) : ⟪u,across u x⟫ = 0 := by
  rw [across_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem update_sq {A : E →ₗ[ℝ] E} (ha : ∀ y, ⟪u,A y⟫ = ⟪u,y⟫) (a : ℝ) (x : E) :
    ‖update A u a x‖^2 = ‖A (across u x)‖^2 + a^2 * ⟪u,x⟫^2 := by
  rw [update_apply, norm_add_sq_real, real_inner_smul_right, real_inner_comm u, ha, along_zero hu,
    norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem update_shift (A : E →ₗ[ℝ] E) (a d : ℝ) {x : E} (hx : ⟪u,x⟫ = 0) :
    update A u a (x + d • u) = A x + (a*d) • u := by
  rw [update_apply, across_apply, inner_add_right, hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, zero_add, add_sub_cancel_right]

omit hu

/-- A finite memory and the recovery factor for each older direction.
If the entire horizon fits in memory, no recovery is necessary. -/
structure Rule (m d : ℕ) where
  θ : ℕ → ℝ
  η : ℝ
  one_le : 1 ≤ η
  lo : ∀ j, 0 ≤ θ j
  hi : ∀ j, θ j ≤ 1
  relax : ∀ j, θ (j+1) ≤ η * θ j
  forget : d ≤ m ∨ ∀ j, m ≤ j → θ j = 1

/-- When a coefficient recovers quickly, the corresponding component of
the next measurement must still be small. The two costs share one budget. -/
structure Rule.Certified {m d : ℕ} (r : Rule m d) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  base : 1 + c ≤ r.η^2
  ratio : ∀ l, ∃ t : ℝ, r.θ l * t = r.θ (l+1) ∧ t^2 + c * r.θ (l+1)^2 ≤ r.η^2

theorem Rule.basic {m d : ℕ} (r : Rule m d) : r.Certified 0 := by
  refine ⟨le_rfl, by simpa using one_le_pow₀ r.one_le (n := 2), fun l => ?_⟩
  rcases (r.lo l).eq_or_lt with h|h
  · have he := r.relax l
    rw [← h, mul_zero] at he
    exact ⟨0, by rw [mul_zero]; exact le_antisymm (r.lo _) he, by simpa using sq_nonneg r.η⟩
  refine ⟨r.θ (l+1) / r.θ l, mul_div_cancel₀ _ h.ne', ?_⟩
  simpa using pow_le_pow_left₀ (div_nonneg (r.lo _) h.le) ((div_le_iff₀ h).mpr (r.relax l)) 2

variable {m d : ℕ} {r : Rule m d} {k : ℕ}

/-- Directions in reverse chronological order and the corresponding
linear measurements. Only directions whose weights are below one
can influence a measurement. -/
structure Memory (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m d : ℕ} (r : Rule m d) (k : ℕ) where
  v : ℕ → E
  small : ∀ j, ‖v j‖ ≤ 1
  start : ∀ j, d ≤ j + k → v j = 0
  A : ℕ → E →ₗ[ℝ] E
  norm : ∀ l x, ‖A l x‖ ≤ ‖x‖
  symm : ∀ l x y, ⟪A l x, y⟫ = ⟪x, A l y⟫
  lift : ∀ {c : ℝ}, r.Certified c → ∀ l x, ∃ y,
    A l y = A (l+1) x ∧ ‖y‖^2 + c * ‖A (l+1) x‖^2 ≤ r.η^2 * ‖x‖^2
  growth : ∀ l x, ‖A (l+1) x‖ ≤ r.η * ‖A l x‖
  fixed : ∀ l u, (∀ i, r.θ (i+l) < 1 → ⟪v i,u⟫ = 0) →
    A l u = u ∧ ∀ y, ⟪u,A l y⟫ = ⟪u,y⟫

namespace Memory

def empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : Rule m d) :
    Memory E r d where
  v := fun _ => 0
  small := by simp
  start := by simp
  A := fun _ => LinearMap.id
  norm := by simp
  symm := by simp
  lift := by
    intro c hc l x
    refine ⟨x, rfl, ?_⟩
    change ‖x‖^2 + c * ‖x‖^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right hc.base (sq_nonneg ‖x‖)]
  growth := fun _ x => le_mul_of_one_le_left (norm_nonneg _) r.one_le
  fixed := fun _ _ _ => ⟨rfl, fun _ => rfl⟩

variable (w : Memory E r k)

def Free (u : E) : Prop := ‖u‖ = 1 ∧ ∀ i, i < m → ⟪w.v i,u⟫ = 0

theorem free_fixed (h : w.Free u) (l : ℕ) :
    w.A l u = u ∧ ∀ y, ⟪u,w.A l y⟫ = ⟪u,y⟫ := by
  apply w.fixed
  intro i hi
  by_cases hlt : i < m
  · exact h.2 _ hlt
  rcases r.forget with h₁|h₁
  · rw [w.start i (by omega), inner_zero_left]
  · rw [h₁ (i+l) (by omega)] at hi
    exact False.elim (lt_irrefl _ hi)

theorem step_fixed (h : w.Free u) (l : ℕ) (z : E)
    (hz : ∀ i, r.θ (i+l) < 1 → ⟪(Nat.casesOn i u w.v : E),z⟫ = 0) :
    update (w.A (l+1)) u (r.θ l) z = z ∧
      ∀ y, ⟪z,update (w.A (l+1)) u (r.θ l) y⟫ = ⟪z,y⟫ := by
  have hh := w.fixed (l+1) z fun i hi => hz (i+1) (by rwa [show i+1+l = i+(l+1) by omega])
  have hj : (r.θ l - 1)*⟪u,z⟫ = 0 := by
    rcases (r.hi l).eq_or_lt with e|e
    · rw [e, sub_self, zero_mul]
    · rw [show ⟪u,z⟫ = 0 from hz 0 (by simpa using e), mul_zero]
  constructor
  · rw [update_apply, across_apply, map_sub, hh.1, map_smul, (w.free_fixed h _).1,
      show r.θ l * ⟪u,z⟫ = ⟪u,z⟫ by linarith, sub_add_cancel]
  · intro y
    rw [update_apply, inner_add_right, hh.2, across_apply, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm u z]
    linarith [congrArg (fun a => ⟪u,y⟫ * a) hj]

theorem step_symm (h : w.Free u) (l : ℕ) (x y : E) :
    ⟪update (w.A (l+1)) u (r.θ l) x, y⟫ =
      ⟪x, update (w.A (l+1)) u (r.θ l) y⟫ := by
  simp only [update_apply, across_apply, map_sub, map_smul, (w.free_fixed h _).1,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, w.symm, real_inner_comm u x]
  ring

theorem step_lift (h : w.Free u) {c : ℝ} (hc : r.Certified c) (l : ℕ) (x : E) :
    ∃ y, update (w.A (l+1)) u (r.θ l) y = update (w.A (l+1+1)) u (r.θ (l+1)) x ∧
      ‖y‖^2 + c * ‖update (w.A (l+1+1)) u (r.θ (l+1)) x‖^2 ≤ r.η^2 * ‖x‖^2 := by
  obtain ⟨y, hy, hb⟩ := w.lift hc (l+1) (across u x)
  obtain ⟨t, ht, hn⟩ := hc.ratio l
  have hz : ⟪u,y⟫ = 0 := by
    rw [← (w.free_fixed h _).2 y, hy, (w.free_fixed h _).2, along_zero h.1]
  refine ⟨y + (t*⟪u,x⟫) • u, ?_, ?_⟩
  · rw [update_shift h.1 _ _ _ hz, update_apply, hy, ← mul_assoc, ht]
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm u y, hz, norm_smul,
    h.1, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, update_sq h.1 (w.free_fixed h _).2,
    ← axis_split h.1 x]
  linarith only [hb, mul_le_mul_of_nonneg_right hn (sq_nonneg ⟪u,x⟫)]

/-- Add one fresh axis. Age one in the previous memory becomes
age zero for all the earlier axes. -/
def push (w : Memory E r (k+1)) (hk : k < d) (h : w.Free u) : Memory E r k where
  v i := Nat.casesOn i u w.v
  small i := by cases i with
    | zero => exact h.1.le
    | succ i => exact w.small i
  start i hi := by
    cases i with
    | zero =>
      exact False.elim (by omega)
    | succ i => exact w.start i (by omega)
  A l := update (w.A (l+1)) u (r.θ l)
  norm l x := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      update_sq h.1 (w.free_fixed h _).2, ← axis_split h.1 x]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (w.norm _ _) _)
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (r.lo l) (r.hi l)))
  symm := w.step_symm h
  lift := w.step_lift h
  growth l x := by
    have hp : 0 ≤ r.η := le_trans zero_le_one r.one_le
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      update_sq h.1 (w.free_fixed h _).2, update_sq h.1 (w.free_fixed h _).2, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (w.growth _ _) _
    · rw [← mul_assoc, ← mul_pow r.η]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (r.lo _) (r.relax _) _) (sq_nonneg _)
  fixed := step_fixed w h

end Memory

end ValueAdversary.Orthogonal
