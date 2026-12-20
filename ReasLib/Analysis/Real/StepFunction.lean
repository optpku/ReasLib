/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real step functions and uniform-grid approximation

Real step functions are constant on the cells cut out by finitely many
breakpoints, with constant tails. They are measurable and have finite range.
Compact step functions have both tails equal to zero.

The uniform-grid construction samples a function at the right endpoint of
each left-open, right-closed cell. If the original function has topological
support inside the grid interval and its oscillation at distances up to one
mesh width is bounded, the same bound controls the pointwise approximation
error everywhere.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 4.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ReasLib

/-- A real-valued step function on `ℝ` is constant on the finitely many intervals cut out by a
strictly increasing finite family of breakpoints, namely on `(-∞, t₀]`, on each
`(tᵢ, tᵢ₊₁]`, and on `(tₙ, ∞)`. -/
def IsStepFunction (h : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧
    ∃ a b : ℝ, ∃ α : Fin n → ℝ,
      h = fun x ↦
        (Set.Iic (t 0)).indicator (fun _ ↦ a) x +
          ∑ k, (Set.Ioc (t (Fin.castSucc k)) (t k.succ)).indicator (fun _ ↦ α k) x +
            (Set.Ioi (t (Fin.last n))).indicator (fun _ ↦ b) x

-- Proof sketch: unfold the representation of a step function, note that `Set.Iic a`,
-- `Set.Ioc a b`, and `Set.Ioi a` are measurable in `ℝ`, each indicator summand is measurable, and
-- finite sums preserve measurability.
/-- Every real-valued step function is measurable. -/
theorem IsStepFunction.measurable {h : ℝ → ℝ} (hh : IsStepFunction h) :
    Measurable h := by
  rcases hh with ⟨n, t, ht, a, b, α, rfl⟩
  -- Each indicator summand is measurable because the defining interval is measurable.
  have hleft : Measurable ((Set.Iic (t 0)).indicator (fun _ : ℝ ↦ a)) :=
    Measurable.indicator measurable_const measurableSet_Iic
  have hmiddle :
      ∀ k : Fin n,
        Measurable
          ((Set.Ioc (t (Fin.castSucc k)) (t k.succ)).indicator (fun _ : ℝ ↦ α k)) := by
    intro k
    exact Measurable.indicator measurable_const measurableSet_Ioc
  have hright : Measurable ((Set.Ioi (t (Fin.last n))).indicator (fun _ : ℝ ↦ b)) :=
    Measurable.indicator measurable_const measurableSet_Ioi
  -- Finite sums preserve measurability, so the whole step function is measurable.
  exact (hleft.add (Finset.measurable_sum Finset.univ fun k _ ↦ hmiddle k)).add hright

/-- A compact real step function is a finite sum of constant indicators of consecutive
left-open, right-closed intervals with strictly increasing breakpoints. It is zero at and
to the left of the first breakpoint and strictly to the right of the last breakpoint. -/
def IsCompactStepFunction (h : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧
    ∃ α : Fin n → ℝ,
      h = fun x ↦
        ∑ k, (Set.Ioc (t (Fin.castSucc k)) (t k.succ)).indicator (fun _ ↦ α k) x

/-- A compact real step function is a step function with both constant tails equal to zero. -/
theorem IsCompactStepFunction.isStepFunction {h : ℝ → ℝ} (hh : IsCompactStepFunction h) :
    IsStepFunction h := by
  rcases hh with ⟨n, t, ht, α, rfl⟩
  refine ⟨n, t, ht, 0, 0, α, ?_⟩
  funext x
  simp

/-- Every compact real step function is measurable. -/
theorem IsCompactStepFunction.measurable {h : ℝ → ℝ} (hh : IsCompactStepFunction h) :
    Measurable h :=
  hh.isStepFunction.measurable

/-- The breakpoints of the uniform grid starting at `-R` with mesh `ρ`. -/
def uniformGridBreakpoint (R ρ : ℝ) {N : ℕ} (k : Fin (N + 1)) : ℝ :=
  -R + (k : ℕ) • ρ

/-- The uniform-grid step approximation of `g` uses its right-endpoint samples on the
left-open, right-closed cells and vanishes on both tails. -/
noncomputable def sampledStepApprox (g : ℝ → ℝ) (R ρ : ℝ) (N : ℕ) : ℝ → ℝ :=
  fun x ↦
    (Set.Iic (uniformGridBreakpoint R ρ (0 : Fin (N + 1)))).indicator (fun _ ↦ 0) x +
      (∑ k : Fin N,
        (Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
          (uniformGridBreakpoint R ρ k.succ)).indicator
          (fun _ ↦ g (uniformGridBreakpoint R ρ k.succ)) x) +
      (Set.Ioi (uniformGridBreakpoint R ρ (Fin.last N))).indicator (fun _ ↦ 0) x

/-- The sampled approximation is the sum of the right-endpoint samples times the cell
indicators, for any mesh and any number of cells. -/
theorem sampledStepApprox_apply (g : ℝ → ℝ) (R ρ : ℝ) (N : ℕ) (x : ℝ) :
    sampledStepApprox g R ρ N x =
      ∑ k : Fin N,
        (Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
          (uniformGridBreakpoint R ρ k.succ)).indicator
          (fun _ ↦ g (uniformGridBreakpoint R ρ k.succ)) x := by
  simp [sampledStepApprox]

/-- A positive mesh gives a strictly increasing family of breakpoints. -/
lemma uniformGridBreakpoint_strictMono {R ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} :
    StrictMono (uniformGridBreakpoint R ρ : Fin (N + 1) → ℝ) := by
  intro i j hij
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast (Fin.lt_def.mp hij)
  simpa [uniformGridBreakpoint, nsmul_eq_mul] using add_lt_add_left
    (mul_lt_mul_of_pos_right hij' hρ) (-R)

/-- A nonnegative mesh gives a monotone family of breakpoints. -/
lemma uniformGridBreakpoint_mono {R ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} :
    Monotone (uniformGridBreakpoint R ρ : Fin (N + 1) → ℝ) := by
  intro i j hij
  have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by
    exact_mod_cast (Fin.le_iff_val_le_val.mp hij)
  simpa [uniformGridBreakpoint, nsmul_eq_mul] using add_le_add_left
    (mul_le_mul_of_nonneg_right hij' hρ) (-R)

/-- With positive mesh, the sampled uniform-grid approximation is a step function. -/
lemma isStepFunction_sampledStepApprox {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) :
    IsStepFunction (sampledStepApprox g R ρ N) := by
  -- The sampled approximation is already written in the required indicator-sum normal form.
  refine ⟨N, uniformGridBreakpoint R ρ, uniformGridBreakpoint_strictMono hρ, 0, 0,
    fun k ↦ g (uniformGridBreakpoint R ρ k.succ), rfl⟩

/-- With positive mesh, the right-endpoint grid approximation is a compact real step function. -/
theorem IsCompactStepFunction.sampled {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) :
    IsCompactStepFunction (sampledStepApprox g R ρ N) := by
  refine ⟨N, uniformGridBreakpoint R ρ, uniformGridBreakpoint_strictMono hρ,
    fun k ↦ g (uniformGridBreakpoint R ρ k.succ), ?_⟩
  funext x
  exact sampledStepApprox_apply g R ρ N x

/-- For a positive mesh, the sampled approximation vanishes at and to the left of
the first breakpoint. -/
lemma sampledStepApprox_eq_zero_of_le_left {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    {x : ℝ} (hx : x ≤ -R) :
    sampledStepApprox g R ρ N x = 0 := by
  let t : Fin (N + 1) → ℝ := uniformGridBreakpoint R ρ
  have hmono : Monotone t := uniformGridBreakpoint_mono hρ.le
  have hsum :
      ∑ k : Fin N, (Set.Ioc (t (Fin.castSucc k)) (t k.succ)).indicator
        (fun _ ↦ g (t k.succ)) x = 0 := by
    -- Every middle interval starts at or to the right of `-R`, so no cell contains `x`.
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : -R ≤ t (Fin.castSucc k) := by
      simpa [t, uniformGridBreakpoint] using
        hmono (show (0 : Fin (N + 1)) ≤ Fin.castSucc k by exact Fin.zero_le _)
    have hxk : x ∉ Set.Ioc (t (Fin.castSucc k)) (t k.succ) := by
      simp [Set.mem_Ioc, not_lt_of_ge (le_trans hx hk)]
    simp [Set.indicator_of_notMem hxk]
  have htail : (Set.Ioi (t (Fin.last N))).indicator (fun _ ↦ 0) x = 0 := by
    simp
  -- The left and right tails are identically zero, and the middle cells are all inactive.
  have hsum' :
      ∑ k : Fin N,
          (Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
              (uniformGridBreakpoint R ρ k.succ)).indicator
            (fun _ ↦ g (uniformGridBreakpoint R ρ k.succ)) x = 0 := by
    simpa [t] using hsum
  calc
    sampledStepApprox g R ρ N x = (0 : ℝ) + 0 + 0 := by
      simp [sampledStepApprox, hsum']
    _ = 0 := by ring_nf

/-- For a positive mesh, the sampled approximation vanishes strictly beyond the last breakpoint. -/
lemma sampledStepApprox_eq_zero_of_right_lt {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    {x : ℝ} (hx : uniformGridBreakpoint R ρ (Fin.last N) < x) :
    sampledStepApprox g R ρ N x = 0 := by
  let t : Fin (N + 1) → ℝ := uniformGridBreakpoint R ρ
  have hmono : Monotone t := uniformGridBreakpoint_mono hρ.le
  have hsum :
      ∑ k : Fin N, (Set.Ioc (t (Fin.castSucc k)) (t k.succ)).indicator
        (fun _ ↦ g (t k.succ)) x = 0 := by
    -- Every cell ends at or before the final breakpoint, so no cell contains `x`.
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : t k.succ ≤ t (Fin.last N) := by
      exact hmono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt k.is_lt))
    have hxk : x ∉ Set.Ioc (t (Fin.castSucc k)) (t k.succ) := by
      simp [Set.mem_Ioc, not_le_of_gt (lt_of_le_of_lt hk hx)]
    simp [Set.indicator_of_notMem hxk]
  have hleft : (Set.Iic (t (0 : Fin (N + 1)))).indicator (fun _ ↦ 0) x = 0 := by
    simp
  -- The two tails are zero by construction, and the middle cells end before `x`.
  have hsum' :
      ∑ k : Fin N,
          (Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
              (uniformGridBreakpoint R ρ k.succ)).indicator
            (fun _ ↦ g (uniformGridBreakpoint R ρ k.succ)) x = 0 := by
    simpa [t] using hsum
  calc
    sampledStepApprox g R ρ N x = (0 : ℝ) + 0 + 0 := by
      simp [sampledStepApprox, hsum']
    _ = 0 := by ring_nf

/-- For a positive mesh, the sampled approximation on each grid cell equals the value
of `g` at the right endpoint. -/
lemma sampledStepApprox_eq_rightSample_on_cell {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    {k : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
      (uniformGridBreakpoint R ρ k.succ)) :
    sampledStepApprox g R ρ N x = g (uniformGridBreakpoint R ρ k.succ) := by
  let t : Fin (N + 1) → ℝ := uniformGridBreakpoint R ρ
  have hmono : Monotone t := uniformGridBreakpoint_mono hρ.le
  have hsum :
      ∑ j : Fin N, (Set.Ioc (t (Fin.castSucc j)) (t j.succ)).indicator
        (fun _ ↦ g (t j.succ)) x = g (t k.succ) := by
    -- Only the unique cell containing `x` contributes to the finite sum.
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hx _
    · intro j _ hj
      have hxj : x ∉ Set.Ioc (t (Fin.castSucc j)) (t j.succ) := by
        rcases lt_or_gt_of_ne hj with hjk | hkj
        · have hu : t j.succ ≤ t (Fin.castSucc k) := by
            exact hmono (Fin.le_iff_val_le_val.mpr
              (Nat.succ_le_of_lt (Fin.lt_def.mp hjk)))
          simp [Set.mem_Ioc, not_le_of_gt (lt_of_le_of_lt hu hx.1)]
        · have hl : t k.succ ≤ t (Fin.castSucc j) := by
            exact hmono (Fin.le_iff_val_le_val.mpr
              (Nat.succ_le_of_lt (Fin.lt_def.mp hkj)))
          simp [Set.mem_Ioc, not_lt_of_ge (le_trans hx.2 hl)]
      simp [Set.indicator_of_notMem hxj]
    · simp
  -- The tails vanish at an interior grid point, so only the active cell remains.
  rw [sampledStepApprox, hsum]
  simp [t]

/-- For a positive mesh, the support of the sampled approximation is contained in the
closed grid interval. -/
lemma sampledStepApprox_support_subset_interval {g : ℝ → ℝ} {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) :
    Function.support (sampledStepApprox g R ρ N) ⊆
      Set.Icc (-R) (uniformGridBreakpoint R ρ (Fin.last N)) := by
  refine Function.support_subset_iff'.2 ?_
  intro x hx
  by_cases hleft : x ≤ -R
  · exact sampledStepApprox_eq_zero_of_le_left hρ hleft
  have hright : uniformGridBreakpoint R ρ (Fin.last N) < x := by
    by_contra hright
    apply hx
    exact ⟨le_of_lt (lt_of_not_ge hleft), le_of_not_gt hright⟩
  exact sampledStepApprox_eq_zero_of_right_lt hρ hright

/-- Every point between the first excluded and last included grid endpoints belongs
to a left-open, right-closed grid cell. -/
private lemma exists_mem_gridCell {R ρ : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioc (-R) (uniformGridBreakpoint R ρ (Fin.last N))) :
    ∃ k : Fin N,
      x ∈ Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
        (uniformGridBreakpoint R ρ k.succ) := by
  have hxcover := Ioc_subset_biUnion_Ioc N (fun n : ℕ ↦ -R + n * ρ) (by
    simpa [uniformGridBreakpoint, nsmul_eq_mul] using hx)
  rcases Set.mem_iUnion.1 hxcover with ⟨i, hxi⟩
  rcases Set.mem_iUnion.1 hxi with ⟨hi, hxcell_nat⟩
  rcases Finset.mem_range.1 hi with hiN
  refine ⟨⟨i, hiN⟩, ?_⟩
  simpa [uniformGridBreakpoint, nsmul_eq_mul] using hxcell_nat

/-- A point in a grid cell is at distance at most one mesh length from the right endpoint. -/
private lemma dist_rightEndpoint_le_mesh {R ρ : ℝ} {N : ℕ} {k : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ioc (uniformGridBreakpoint R ρ (Fin.castSucc k))
      (uniformGridBreakpoint R ρ k.succ)) :
    dist x (uniformGridBreakpoint R ρ k.succ) ≤ ρ := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have hstep :
      uniformGridBreakpoint R ρ k.succ =
        uniformGridBreakpoint R ρ (Fin.castSucc k) + ρ := by
    simp [uniformGridBreakpoint, nsmul_eq_mul]
    ring_nf
  rw [hstep]
  linarith [hx.1]

/-- For a positive mesh, each cell right endpoint belongs to the closed grid interval. -/
private lemma gridRightEndpoint_mem {R ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) {k : Fin N} :
    uniformGridBreakpoint R ρ k.succ ∈
      Set.Icc (-R) (uniformGridBreakpoint R ρ (Fin.last N)) := by
  have hmono : Monotone (uniformGridBreakpoint R ρ : Fin (N + 1) → ℝ) :=
    uniformGridBreakpoint_mono hρ.le
  have hk_left : -R ≤ uniformGridBreakpoint R ρ k.succ := by
    have hzero_le : (0 : Fin (N + 1)) ≤ k.succ := Fin.zero_le _
    calc
      -R = uniformGridBreakpoint R ρ (0 : Fin (N + 1)) := by
        simp [uniformGridBreakpoint]
      _ ≤ uniformGridBreakpoint R ρ k.succ := hmono hzero_le
  have hk_right :
      uniformGridBreakpoint R ρ k.succ ≤ uniformGridBreakpoint R ρ (Fin.last N) := by
    have hsucc_le : k.succ ≤ Fin.last N := by
      exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt k.is_lt)
    exact hmono hsucc_le
  exact ⟨hk_left, hk_right⟩

/-- For a positive mesh `ρ`, if the topological support of `g` lies in the open grid interval
and `g` varies by at most `c ≥ 0` over distances at most `ρ` in the closed grid interval,
then the sampled approximation has pointwise error at most `c` everywhere. -/
lemma dist_sampledStepApprox_le_of_mesh {g : ℝ → ℝ} {R ρ c : ℝ} {N : ℕ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hsub : tsupport g ⊆ Set.Ioo (-R) (uniformGridBreakpoint R ρ (Fin.last N)))
    (hmod : ∀ ⦃x y⦄,
      x ∈ Set.Icc (-R) (uniformGridBreakpoint R ρ (Fin.last N)) →
      y ∈ Set.Icc (-R) (uniformGridBreakpoint R ρ (Fin.last N)) →
      dist x y ≤ ρ → dist (g x) (g y) ≤ c) :
    ∀ x, dist (g x) (sampledStepApprox g R ρ N x) ≤ c := by
  intro x
  by_cases hleft : x ≤ -R
  · have hxnot : x ∉ tsupport g := by
      intro hxmem
      exact not_lt_of_ge hleft (hsub hxmem).1
    -- On the left tail both functions vanish, so the error is zero.
    simp [sampledStepApprox_eq_zero_of_le_left hρ hleft,
      image_eq_zero_of_notMem_tsupport hxnot, hc]
  by_cases hright : uniformGridBreakpoint R ρ (Fin.last N) < x
  · have hxnot : x ∉ tsupport g := by
      intro hxmem
      linarith [(hsub hxmem).2]
    -- On the right tail both functions vanish, so the error is zero.
    simp [sampledStepApprox_eq_zero_of_right_lt hρ hright,
      image_eq_zero_of_notMem_tsupport hxnot, hc]
  have hxI :
      x ∈ Set.Ioc (-R) (uniformGridBreakpoint R ρ (Fin.last N)) := by
    exact ⟨lt_of_not_ge hleft, le_of_not_gt hright⟩
  obtain ⟨k, hxcell⟩ := exists_mem_gridCell hxI
  -- Inside a cell, compare `g x` with the right-endpoint sample via the uniform modulus.
  simpa [sampledStepApprox_eq_rightSample_on_cell hρ hxcell] using hmod
    ⟨le_of_lt (lt_of_not_ge hleft), le_of_not_gt hright⟩
    (gridRightEndpoint_mem hρ) (dist_rightEndpoint_le_mesh hxcell)

/-- A real-valued step function on `ℝ` has finite range. -/
theorem IsStepFunction.finite_range {h : ℝ → ℝ} (hh : IsStepFunction h) :
    (Set.range h).Finite := by
  classical
  rcases hh with ⟨n, t, ht, a, b, α, rfl⟩
  let choices : Bool × (Fin n → Bool) × Bool → ℝ := fun u ↦
    (if u.1 then a else 0) + (∑ k : Fin n, if u.2.1 k then α k else 0) + if u.2.2 then b else 0
  -- A step function factors through the finite Boolean data recording which indicators fire.
  refine (Set.finite_range choices).subset ?_
  rintro y ⟨x, rfl⟩
  refine ⟨(decide (x ∈ Set.Iic (t 0)),
      fun k : Fin n ↦ decide (x ∈ Set.Ioc (t (Fin.castSucc k)) (t k.succ)),
      decide (x ∈ Set.Ioi (t (Fin.last n)))), ?_⟩
  simp [choices, Set.indicator_apply]

/-- The mesh `2 * R / (n + 1)` makes the last breakpoint of the grid with `n + 1` cells equal
to `R`. -/
lemma uniformGridBreakpoint_last_eq_rightEndpoint {R : ℝ} {n : ℕ} :
    uniformGridBreakpoint R (2 * R / (n + 1 : ℝ)) (Fin.last (n + 1)) = R := by
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  -- Evaluate the last breakpoint and simplify the resulting affine expression.
  rw [uniformGridBreakpoint, Fin.val_last, nsmul_eq_mul]
  have hmul : (↑(n + 1) : ℝ) * (2 * R / (↑n + 1)) = 2 * R := by
    have hcast : (↑(n + 1) : ℝ) = ↑n + 1 := by
      norm_num [Nat.cast_add]
    rw [hcast]
    field_simp [hN]
  calc
    -R + (↑(n + 1) : ℝ) * (2 * R / (↑n + 1)) = -R + 2 * R := by rw [hmul]
    _ = R := by ring_nf

end ReasLib
