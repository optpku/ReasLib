/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.WithTopFunction
import ReasLib.Data.NNReal.Bounds
import ReasLib.Dynamics.OmegaLimit
public import ReasLib.Optimization.Proximal.WithTop
import Mathlib.Analysis.Calculus.ContDiff.Operations
import ReasLib.Optimization.Algorithms.ProximalGradient.WithTopDescent
import ReasLib.Optimization.Proximal.WithTop.Regularity

/-!
# Two-block proximal alternating linearized minimization

A PALM step applies two proximal updates using partial gradients of
the smooth coupling. The second update uses the new first block, and
the proximal coefficients are formed from the respective slice
moduli and multipliers. A run is an initialized sequence of such steps.

The module gives sufficient conditions for successors and runs to
exist, identifies the omega-limit set through convergent subsequences,
and proves objective decrease for convex block penalties at the
unscaled Lipschitz moduli.
-/

public section

open scoped NNReal

namespace PALM

section

variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
  (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0) (L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0)
  (γ₁ γ₂ : ℝ)

/-- The set of legal successors of `s` under a PALM step. The second proximal update uses
the newly chosen first block, and both proximal coefficients must be positive. -/
@[expose] def step (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {t |
    let c : ℝ := γ₁ * L₁ s.2
    let d : ℝ := γ₂ * L₂ t.1
    (0 < c ∧ t.1 ∈ Moreau.prox f c (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1)) ∧
      (0 < d ∧ t.2 ∈ Moreau.prox g d (s.2 - d⁻¹ • gradient (fun y ↦ H (t.1, y)) s.2))}

/-- Membership in the successor set is equivalent to the two ordered proximal updates
with positive coefficients. -/
theorem mem_step_iff (s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    t ∈ step f g H L₁ L₂ γ₁ γ₂ s ↔
      let c : ℝ := γ₁ * L₁ s.2
      let d : ℝ := γ₂ * L₂ t.1
      (0 < c ∧ t.1 ∈ Moreau.prox f c (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1)) ∧
        (0 < d ∧ t.2 ∈ Moreau.prox g d (s.2 - d⁻¹ • gradient (fun y ↦ H (t.1, y)) s.2)) := by
  -- Unfolding successor membership exposes the two updates, with the second using t.1.
  rfl

/-- A PALM run starts at `s₀` and takes a legal step at every index. -/
@[expose] def IsRun (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : Prop :=
  z 0 = s₀ ∧ ∀ k : ℕ, z (k + 1) ∈ step f g H L₁ L₂ γ₁ γ₂ (z k)

/-- A sequence is a PALM run exactly when it has the given start and successive pairs
belong to the prescribed successor sets. -/
theorem isRun_iff_step (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z ↔
      z 0 = s₀ ∧ ∀ k : ℕ, z (k + 1) ∈ step f g H L₁ L₂ γ₁ γ₂ (z k) := by
  -- The run predicate is defined by initialization and membership at each successor index.
  rfl

/-- An ordered PALM successor exists if both multipliers exceed one, the first modulus
is positive, and a first-block proximal minimizer has a positive second modulus.
The second update uses that minimizer and requires `g` to be proper, lower
semicontinuous, and bounded below. -/
theorem step_nonempty (hgProper : WithTop.IsProper g)
    (hgLsc : LowerSemicontinuous g) (hgBounded : BddBelow (Set.range g))
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hL₁ : 0 < L₁ s.2)
    (hNext : let c : ℝ := γ₁ * L₁ s.2
      ∃ nextX ∈ Moreau.prox f c (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1),
        0 < L₂ nextX) :
    (step f g H L₁ L₂ γ₁ γ₂ s).Nonempty := by
  -- Freeze the second update at the supplied first-block minimizer.
  obtain ⟨nextX, hx, hL₂⟩ := hNext
  let d : ℝ := γ₂ * L₂ nextX
  have hd : 0 < d := mul_pos (zero_lt_one.trans hγ₂) (NNReal.coe_pos.mpr hL₂)
  obtain ⟨nextY, hy⟩ := (Moreau.nonempty_isCompact_prox_of_pos g hgProper hgLsc hgBounded
    (s.2 - d⁻¹ • gradient (fun y ↦ H (nextX, y)) s.2) d hd).1
  -- The two minimizers and positive coefficients certify the ordered successor.
  have hc : 0 < γ₁ * (L₁ s.2 : ℝ) :=
    mul_pos (zero_lt_one.trans hγ₁) (NNReal.coe_pos.mpr hL₁)
  exact ⟨(nextX, nextY), (mem_step_iff f g H L₁ L₂ γ₁ γ₂ s _).mpr ⟨⟨hc, hx⟩, hd, hy⟩⟩

/-- For proper, lower semicontinuous, bounded-below block penalties and multipliers
greater than one, flooring both block moduli by positive constants gives a PALM run
from any initial pair. The floors ensure positive coefficients for every candidate
before either proximal update is chosen. -/
theorem exists_run_max_moduli (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hfBounded : BddBelow (Set.range f)) (hgProper : WithTop.IsProper g)
    (hgLsc : LowerSemicontinuous g) (hgBounded : BddBelow (Set.range g))
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (μ₁ μ₂ : NNReal) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ∃ z, IsRun f g H
      (fun y ↦ max (L₁ y) μ₁) (fun x ↦ max (L₂ x) μ₂) γ₁ γ₂ s₀ z := by
  -- The floors ensure a legal successor at every state, before choosing a run.
  have hTotal (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
      (step f g H (fun y ↦ max (L₁ y) μ₁) (fun x ↦ max (L₂ x) μ₂) γ₁ γ₂ s).Nonempty := by
    let c : ℝ := γ₁ * (max (L₁ s.2) μ₁ : NNReal)
    have hc : 0 < c :=
      NNReal.mul_coe_pos_of_pos_le μ₁ _ γ₁ hμ₁ (le_max_right _ _) (zero_lt_one.trans hγ₁)
    obtain ⟨nextX, hx⟩ := (Moreau.nonempty_isCompact_prox_of_pos f hfProper hfLsc hfBounded
      (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1) c hc).1
    exact step_nonempty f g H _ _ γ₁ γ₂ hgProper hgLsc hgBounded hγ₁ hγ₂ s
      (hμ₁.trans_le (le_max_right _ _)) ⟨nextX, hx, hμ₂.trans_le (le_max_right _ _)⟩
  -- Iterate the chosen successor, whose membership specification holds at every iterate.
  choose next hNext using hTotal
  refine ⟨fun k ↦ next^[k] s₀, (isRun_iff_step f g H _ _ γ₁ γ₂ s₀ _).mpr ⟨rfl, ?_⟩⟩
  intro k
  rw [Function.iterate_succ_apply']
  exact hNext _

end

/-- A proximal alternating linearized minimization (PALM) run starts at `s₀` and
satisfies the two ordered proximal updates with positive coefficients at each index.
The block objectives are proper and lower semicontinuous, the coupling `H` is `C¹`
with partial-gradient Lipschitz moduli `L₁` and `L₂`, and both multipliers exceed one.
The second update uses the newly selected first block. -/
theorem isRun_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
    (L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0) (L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0)
    (hL₁ : ∀ y, LipschitzWith (L₁ y) (gradient (fun x ↦ H (x, y))))
    (hL₂ : ∀ x, LipschitzWith (L₂ x) (gradient (fun y ↦ H (x, y))))
    (γ₁ γ₂ : ℝ) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    PALM.IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z ↔
      z 0 = s₀ ∧ ∀ k : ℕ,
        let s := z k
        let t := z (k + 1)
        let c : ℝ := γ₁ * L₁ s.2
        let d : ℝ := γ₂ * L₂ t.1
        (0 < c ∧ t.1 ∈ Moreau.prox f c (s.1 - c⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1)) ∧
          (0 < d ∧ t.2 ∈ Moreau.prox g d (s.2 - d⁻¹ • gradient (fun y ↦ H (t.1, y)) s.2)) := by
  -- The initial state is unchanged; step membership gives both updates, with the second using t.1.
  rfl

/-- The ω-limit set of a fixed PALM run consists of the limits of its subsequences
with strictly increasing indices in the product of the two Euclidean blocks. -/
theorem mem_omegaLimit_iff_subseq_tendsto {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0) (L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0)
    (γ₁ γ₂ : ℝ) (start limitPoint : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (trajectory : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hRun : PALM.IsRun f g H L₁ L₂ γ₁ γ₂ start trajectory) :
    limitPoint ∈ omegaLimit Filter.atTop (fun k (_ : Unit) ↦ trajectory k) {()} ↔
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        Filter.Tendsto (trajectory ∘ subseq) Filter.atTop (nhds limitPoint) := by
  exact mem_omegaLimit_singleton_iff_subseq_tendsto (fun k (_ : Unit) ↦ trajectory k) () limitPoint

/-- At unit multipliers the two proximal coefficients are exactly
the block Lipschitz moduli. -/
private lemma mem_step_at_moduli_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0} {L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0}
    {s next : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    next ∈ PALM.step f g H L₁ L₂ 1 1 s ↔
      (0 < (L₁ s.2 : ℝ) ∧ next.1 ∈ Moreau.prox f (L₁ s.2)
        (s.1 - (L₁ s.2 : ℝ)⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1)) ∧
      (0 < (L₂ next.1 : ℝ) ∧ next.2 ∈ Moreau.prox g (L₂ next.1)
        (s.2 - (L₂ next.1 : ℝ)⁻¹ • gradient (fun y ↦ H (next.1, y)) s.2)) := by
  -- Removing the unit multipliers preserves both block updates.
  simpa only [one_mul] using mem_step_iff f g H L₁ L₂ 1 1 s next

/-- At the uninflated moduli a chosen first proximal update extends to a full
PALM step when both coefficients are positive and `g` is proper, lower semicontinuous, and
bounded below. The second coefficient is evaluated at the chosen first block. -/
theorem exists_step_at_moduli {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0) (L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (hgBounded : BddBelow (Set.range g))
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (hc : 0 < L₁ s.2) (hd : 0 < L₂ xNext)
    (hxNext : xNext ∈ Moreau.prox f (L₁ s.2)
      (s.1 - (L₁ s.2 : ℝ)⁻¹ • gradient (fun x ↦ H (x, s.2)) s.1)) :
    ∃ yNext, (xNext, yNext) ∈ PALM.step f g H L₁ L₂ 1 1 s := by
  -- Keep the first update and take a minimizer at the resulting second-block center.
  have hcReal : 0 < (L₁ s.2 : ℝ) := by exact_mod_cast hc
  have hdReal : 0 < (L₂ xNext : ℝ) := by exact_mod_cast hd
  obtain ⟨yNext, hyNext⟩ := (Moreau.nonempty_isCompact_prox_of_pos g hgProper hgLsc hgBounded
    (s.2 - (L₂ xNext : ℝ)⁻¹ • gradient (fun y ↦ H (xNext, y)) s.2) (L₂ xNext) hdReal).1
  exact ⟨yNext, mem_step_at_moduli_iff.mpr ⟨⟨hcReal, hxNext⟩, ⟨hdReal, hyNext⟩⟩⟩

/-- With convex block penalties and a smooth coupling whose partial gradients have
Lipschitz moduli `L₁` and `L₂`, a PALM step with unit multipliers decreases the objective
by at least the squared block moves weighted by half of `L₁ s.2` and `L₂ next.1`. -/
theorem step_at_moduli_decrease {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hfBounded : BddBelow (Set.range f))
    (hfConvex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ WithTop.some p.2})
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (hgBounded : BddBelow (Set.range g))
    (hgConvex : Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | g p.1 ≤ WithTop.some p.2})
    (hH : ContDiff ℝ 1 H)
    (L₁ : EuclideanSpace ℝ (Fin m) → ℝ≥0) (L₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0)
    (hL₁ : ∀ y, LipschitzWith (L₁ y) (gradient (fun x ↦ H (x, y))))
    (hL₂ : ∀ x, LipschitzWith (L₂ x) (gradient (fun y ↦ H (x, y))))
    {s next : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hs₁ : s.1 ∈ withTopEffectiveDomain f) (hs₂ : s.2 ∈ withTopEffectiveDomain g)
    (hNext : next ∈ PALM.step f g H L₁ L₂ 1 1 s) :
    WithTop.some (H next) + f next.1 + g next.2 ≤
      WithTop.some (H s - ((L₁ s.2 : ℝ) / 2) * ‖next.1 - s.1‖ ^ 2
        - ((L₂ next.1 : ℝ) / 2) * ‖next.2 - s.2‖ ^ 2) + f s.1 + g s.2 := by
  -- Apply convex proximal descent along each slice, using the new first block in the second.
  obtain ⟨⟨hc, hx⟩, ⟨hd, hy⟩⟩ := mem_step_at_moduli_iff.mp hNext
  have hSmooth₁ : ContDiff ℝ 1 (fun x ↦ H (x, s.2)) := hH.comp (contDiff_prodMk_left s.2)
  have hSmooth₂ : ContDiff ℝ 1 (fun y ↦ H (next.1, y)) := hH.comp (contDiff_prodMk_right next.1)
  have hFirst := Moreau.prox_gradient_decrease_of_convex hSmooth₁ (hL₁ s.2) hfProper hfLsc hfBounded
    hfConvex hc hs₁ hx
  have hSecond := Moreau.prox_gradient_decrease_of_convex hSmooth₂ (hL₂ next.1) hgProper hgLsc hgBounded
    hgConvex hd hs₂ hy
  simp only [sub_half] at hFirst hSecond
  let firstCost := ((L₁ s.2 : ℝ) / 2) * ‖next.1 - s.1‖ ^ 2
  let secondCost := ((L₂ next.1 : ℝ) / 2) * ‖next.2 - s.2‖ ^ 2
  let mid := H (next.1, s.2)
  -- At the intermediate iterate the smooth value and the unchanged penalties line up.
  calc
    WithTop.some (H next) + f next.1 + g next.2 =
        (WithTop.some (H next) + g next.2) + f next.1 := ?_
    _ ≤ (WithTop.some (mid - secondCost) + g s.2) + f next.1 :=
      add_le_add_left hSecond _
    _ = (WithTop.some mid + f next.1) + g s.2 + WithTop.some (-secondCost) := ?_
    _ ≤ (WithTop.some (H s - firstCost) + f s.1) + g s.2 + WithTop.some (-secondCost) :=
      add_le_add_left (add_le_add_left hFirst _) _
    _ = WithTop.some (H s - firstCost - secondCost) + f s.1 + g s.2 := ?_
  · ac_rfl
  · rw [sub_eq_add_neg, WithTop.coe_add]
    ac_rfl
  · rw [sub_eq_add_neg (H s - firstCost), WithTop.coe_add]
    ac_rfl

end PALM
