module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open scoped ENNReal

universe u

noncomputable section

variable {E V : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A jointly convex real-valued term plus a convex extended-real penalty depending on the second coordinate is convex on the product space. -/
lemma joint_convex_split_objective_is_convex_function
    {h : E × V → ℝ} {q : V → EReal}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hq_ne_bot : ∀ v : V, q v ≠ ⊥)
    (hq_convex : is_convex_function q) :
    is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2) := by
  have hh_pair : is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal))) := by
    simpa using Function.toEReal_isConvexFunction hh_convex
  have hq_pair : is_convex_function (fun p : E × V ↦ q p.2) := by
    simpa using
      is_convex_function_precompose_linearMap_add
        (f := q)
        hq_convex
        (LinearMap.snd ℝ E V)
        (0 : V)
  have hh_pair_ne_bot : ∀ p : E × V, (((h p : ℝ) : EReal)) ≠ ⊥ := by
    intro p
    simp
  have hq_pair_ne_bot : ∀ p : E × V, q p.2 ≠ ⊥ := fun p ↦ hq_ne_bot p.2
  simpa [Pi.add_apply] using
    is_convex_function_pointwise_add hh_pair hq_pair hh_pair_ne_bot hq_pair_ne_bot

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Reattaching a frozen inactive penalty preserves the active-slice support inequality. -/
lemma active_slice_support_with_frozen_inactive_penalty
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g) :
    ∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal) := by
  intro y
  simpa [add_assoc, add_left_comm, add_comm] using
    add_le_add_right (hactive_subgrad.2 y) (q v0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A zero inactive-slice subgradient is equivalent to the corresponding frozen active-point
support inequality. -/
lemma inactive_slice_support_of_zero_subgradient
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V}
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    ∀ v : V,
      (((h (x0, v) : ℝ) : EReal)) + q v ≥
        (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  intro v
  simpa using hzero_subgrad.2 v

/-- An active-slice subgradient and a zero inactive-slice subgradient yield the corresponding active and inactive support inequalities. -/
lemma pair_support_of_active_slice_subgradient_and_inactive_zero_subgradient
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hH_convex :
      is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2))
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g)
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    (∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal)) ∧
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  let _ := hH_convex
  have hactive_support :
      ∀ y : E,
        (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
          ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal) :=
    active_slice_support_with_frozen_inactive_penalty
      (q := q)
      (x0 := x0)
      (v0 := v0)
      (g := g)
      hactive_subgrad
  have hinactive_support :
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0 :=
    inactive_slice_support_of_zero_subgradient
      (h := h)
      (q := q)
      (x0 := x0)
      (v0 := v0)
      hzero_subgrad
  exact ⟨hactive_support, hinactive_support⟩


end
