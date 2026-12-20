/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Minimizer
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Bornology.Constructions
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Data.EReal.Basic

/-!
# Cyclic alternating minimization

An exact cyclic trajectory starts in the effective domain. Each block
minimizes the objective with earlier blocks fixed at their new values and
later blocks fixed at their previous values.

The fixed-base block argmin holds all other coordinates at one point.
For a lower semicontinuous objective with bounded real sublevel sets,
this argmin is nonempty at an effective-domain point when the active
block space is proper.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/-- The mixed block state used in the `i`-th alternating-minimization subproblem: blocks strictly
before `i` come from the next outer iterate `xNext`, the `i`-th block is the candidate value
`xi`, and blocks from `i + 1` onward remain those of the current iterate `xk`. -/
def alternating_minimization_partial_state
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) : (j : Fin p) → Ei j :=
  fun j ↦ if j.1 < i.1 then xNext j else Function.update xk i xi j

/-- At the active block, `alternating_minimization_partial_state xk xNext i xi` takes the candidate
value `xi`. -/
@[simp] theorem alternating_minimization_partial_state_apply_self
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xNext i xi i = xi := by
  simp [alternating_minimization_partial_state]

/-- In the fixed-base case `xNext = xk`, the mixed state is exactly the block update
`Function.update xk i xi`. -/
@[simp] theorem alternating_minimization_partial_state_base
    (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xk i xi = Function.update xk i xi := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [alternating_minimization_partial_state]
  · simp [alternating_minimization_partial_state, hji]

/-- The `i`-th block objective of alternating minimization obtained by freezing the earlier blocks
at their updated values from `xNext` and the later blocks at their old values from `xk`. -/
def alternating_minimization_block_objective
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) : Ei i → EReal :=
  fun xi ↦ F (alternating_minimization_partial_state xk xNext i xi)

/-- Evaluating the `i`-th alternating-minimization block objective at `xi` applies `F` to the
corresponding mixed block state. -/
@[simp] theorem alternating_minimization_block_objective_apply
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xNext i xi =
      F (alternating_minimization_partial_state xk xNext i xi) := by
  rfl

/-- In the fixed-base case `xNext = xk`, the one-block objective evaluates by updating
only the active block `i`. -/
@[simp] theorem alternating_minimization_block_objective_base_apply
    (F : ((i : Fin p) → Ei i) → EReal) (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xk i xi = F (Function.update xk i xi) := by
  rw [alternating_minimization_block_objective_apply, alternating_minimization_partial_state_base]

/-- A sequence follows cyclic alternating minimization when it starts in the effective domain
and each next block value globally minimizes the objective with earlier blocks taken from the
next iterate and later blocks taken from the current iterate. -/
class is_alternating_minimization_trajectory
    (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i) : Prop where
  /-- The initial iterate lies in the effective domain of the objective. -/
  zero_mem_effective_domain : x 0 ∈ effective_domain F
  /-- Each next block value globally minimizes its mixed block objective. -/
  step_isMinOn (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i)

/-- An alternating-minimization trajectory canonically yields the effective-domain fact for its
initial iterate. -/
instance alternating_minimization_trajectory_zero_fact
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    [h : is_alternating_minimization_trajectory F x] :
    Fact (x 0 ∈ effective_domain F) where
  out := h.zero_mem_effective_domain

/-- An alternating-minimization trajectory starts from a point of `dom(F)`. -/
@[simp] theorem is_alternating_minimization_trajectory_zero
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) :
    x 0 ∈ effective_domain F := by
  exact h.zero_mem_effective_domain

/-- At each outer iteration and each block, an alternating-minimization trajectory chooses the
next block value from the argmin set of the corresponding mixed block objective. -/
theorem is_alternating_minimization_trajectory_step
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i) := by
  exact h.step_isMinOn k i

/-- The set of minimizers of the coordinate objective obtained by fixing every other coordinate at the base point. -/
abbrev alternating_minimization_argmin
    (F : ((i : Fin p) → Ei i) → EReal) (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    Set (Ei i) :=
  unconstrained_problem_solutions (alternating_minimization_block_objective F xBar xBar i)

/-- The fixed-base coordinate argmin is the global minimizer set of the specialized block objective. -/
theorem alternating_minimization_argmin_def
    (F : ((i : Fin p) → Ei i) → EReal) (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    alternating_minimization_argmin F xBar i =
      unconstrained_problem_solutions (alternating_minimization_block_objective F xBar xBar i) :=
  rfl

/-- A point belongs to the fixed-base coordinate argmin exactly when it globally minimizes the specialized block objective. -/
@[simp] theorem mem_alternating_minimization_argmin_iff
    {F : ((i : Fin p) → Ei i) → EReal} {xBar : (i : Fin p) → Ei i} {i : Fin p} {y : Ei i} :
    y ∈ alternating_minimization_argmin F xBar i ↔
      IsMinOn (alternating_minimization_block_objective F xBar xBar i) Set.univ y :=
  mem_unconstrained_problem_solutions_iff

/-- A point belongs to the fixed-base coordinate argmin exactly when it minimizes the objective along that coordinate update. -/
@[simp] theorem mem_alternating_minimization_argmin_update_iff
    {F : ((i : Fin p) → Ei i) → EReal} {xBar : (i : Fin p) → Ei i} {i : Fin p} {y : Ei i} :
    y ∈ alternating_minimization_argmin F xBar i ↔
      IsMinOn (fun yi ↦ F (Function.update xBar i yi)) Set.univ y := by
  have hfun :
      alternating_minimization_block_objective F xBar xBar i =
        fun yi ↦ F (Function.update xBar i yi) := by
    funext yi
    exact alternating_minimization_block_objective_base_apply F xBar i yi
  rw [mem_alternating_minimization_argmin_iff, hfun]

section

variable [∀ i, PseudoMetricSpace (Ei i)]

/-- Restricting a lower semicontinuous objective to a fixed-base coordinate update preserves lower semicontinuity. -/
lemma alternating_minimization_block_update_lowerSemicontinuous
    (F : ((i : Fin p) → Ei i) → EReal) (hF_closed : LowerSemicontinuous F)
    (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    LowerSemicontinuous (fun yi ↦ F (Function.update xBar i yi)) := by
  -- Transfer lower semicontinuity along the continuous coordinate-update section.
  simpa [Function.comp] using! hF_closed.comp (continuous_const.update i continuous_id)

/-- Bounded real sublevel sets of an objective induce bounded real sublevel sets of each fixed-base coordinate restriction. -/
lemma alternating_minimization_block_real_sublevel_bounded
    (F : ((i : Fin p) → Ei i) → EReal)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    ∀ α : ℝ, Bornology.IsBounded {yi | F (Function.update xBar i yi) ≤ (α : EReal)} := by
  intro α
  let S : Set ((j : Fin p) → Ei j) := {x | F x ≤ (α : EReal)}
  have hsubset : {yi | F (Function.update xBar i yi) ≤ (α : EReal)} ⊆ (fun x ↦ x i) '' S := by
    intro yi hyi
    refine ⟨Function.update xBar i yi, ?_, ?_⟩
    · simpa [S] using hyi
    · simp
  -- The coordinate projection of a bounded ambient sublevel set is bounded.
  have himage : Bornology.IsBounded ((fun x ↦ x i) '' S) := by
    simpa using (hlevel α).image_eval i
  exact himage.subset hsubset


end

/-- If the objective attains bottom at the base point, the base coordinate globally minimizes its coordinate restriction. -/
lemma alternating_minimization_block_bottom_base_isMinOn
    (F : ((i : Fin p) → Ei i) → EReal)
    (xBar : (i : Fin p) → Ei i) (i : Fin p) (hbot : F xBar = ⊥) :
    IsMinOn (fun yi ↦ F (Function.update xBar i yi)) Set.univ (xBar i) := by
  -- The witness `xBar i` gives the bottom objective value on the slice.
  rw [isMinOn_univ_iff]
  intro yi
  calc
    F (Function.update xBar i (xBar i)) = ⊥ := by simp [hbot]
    _ ≤ F (Function.update xBar i yi) := by exact bot_le

section

variable [∀ i, PseudoMetricSpace (Ei i)]

/-- A lower semicontinuous objective with bounded real sublevel sets has a nonempty coordinate argmin at every effective-domain point when the selected coordinate space is proper. -/
theorem alternating_minimization_argmin_nonempty_of_mem_effective_domain
    (F : ((i : Fin p) → Ei i) → EReal) (hF_closed : LowerSemicontinuous F)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (xBar : (i : Fin p) → Ei i) (hxBar : xBar ∈ effective_domain F) (i : Fin p)
    [ProperSpace (Ei i)] :
    (alternating_minimization_argmin F xBar i).Nonempty := by
  let G : Ei i → EReal := fun yi ↦ F (Function.update xBar i yi)
  by_cases hbot : F xBar = ⊥
  · refine ⟨xBar i, ?_⟩
    -- In the bottom branch, the current block value already minimizes the slice globally.
    rw [mem_alternating_minimization_argmin_update_iff]
    exact alternating_minimization_block_bottom_base_isMinOn F xBar i hbot
  · have hG_closed : LowerSemicontinuous G :=
      alternating_minimization_block_update_lowerSemicontinuous F hF_closed xBar i
    have hxBar_top : F xBar ≠ ⊤ := (mem_effective_domain.mp hxBar).ne
    have hxBar_toReal : ((((F xBar).toReal : ℝ) : EReal)) = F xBar :=
      EReal.coe_toReal hxBar_top hbot
    let C : Set (Ei i) := {yi | G yi ≤ (((F xBar).toReal : ℝ) : EReal)}
    have hC_closed : IsClosed C := by
      -- Lower semicontinuity makes the real sublevel set of the slice closed.
      simpa [C] using! hG_closed.isClosed_preimage ((((F xBar).toReal : ℝ) : EReal))
    have hC_bounded : Bornology.IsBounded C := by
      -- Boundedness is inherited from the ambient real sublevel set of `F`.
      simpa [C, G] using
        alternating_minimization_block_real_sublevel_bounded F hlevel xBar i ((F xBar).toReal)
    have hC_compact : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bounded
    have hxBarC : xBar i ∈ C := by
      -- The base block lies in the chosen real sublevel set because updating it leaves `xBar`
      -- unchanged.
      simp [C, G, hxBar_toReal]
    have hxBarG : xBar i ∈ effective_domain G := by
      -- The slice is finite at `xBar i` because `G (xBar i) = F xBar < ⊤`.
      simpa [G] using hxBar
    obtain ⟨y, hyCdom, hyminC⟩ :=
      exists_isMinOn_on_compact
        G
        C
        (hG_closed.lowerSemicontinuousOn C)
        hC_compact
        ⟨xBar i, ⟨hxBarC, hxBarG⟩⟩
    have hymin_univ : IsMinOn G Set.univ y :=
      -- A minimizer on the compact sublevel set is already global.
      isMinOn_univ_of_isMinOn_sublevel hyCdom.1 hyminC
    refine ⟨y, ?_⟩
    -- Return to the coordinate argmin set.
    rw [mem_alternating_minimization_argmin_update_iff]
    simpa [G] using hymin_univ

end

end
