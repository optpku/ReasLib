/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Approximating a constrained minimum by unconstrained local minima -/

public section

open Metric Filter Topology

namespace VanishingPenalty

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- A continuous nonnegative penalty vanishing on the feasible set gives unconstrained
local minima approaching a prescribed constrained minimum. The squared distance ensures
that any cluster point in the localisation ball equals the prescribed point. -/
theorem exists_localMin_seq {a : E} {f p : E → ℝ}
    (hf : ∀ᶠ x in 𝓝 a, ContinuousAt f x)
    (hp : ∀ᶠ x in 𝓝 a, ContinuousAt p x)
    (hn : ∀ x, 0 ≤ p x) (ha : p a = 0)
    (hmin : IsLocalMinOn f {x | p x = 0} a) :
    ∃ (x : ℕ → E) (t : ℕ → ℝ), Tendsto x atTop (𝓝 a) ∧
      Tendsto t atTop (𝓝 0) ∧ (∀ k, 0 < t k) ∧
      ∀ᶠ k in atTop, IsLocalMin (fun y => t k * (f y + ‖y - a‖ ^ 2) + p y) (x k) := by
  have hl : ∀ᶠ y in 𝓝 a, p y = 0 → f a ≤ f y :=
    eventually_nhdsWithin_iff.mp hmin
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.mp (hl.and (hf.and hp))
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (y : E) := f y + ‖y - a‖ ^ 2
  have hga : g a = f a := by simp [g]
  have hg (y : E) (hy : y ∈ closedBall a r) : ContinuousAt g y :=
    (hball hy).2.1.add ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hc := isCompact_closedBall a r
  have hmem := mem_closedBall_self (x := a) hr.le
  have hex (k : ℕ) := hc.exists_isMinOn ⟨a, hmem⟩
    (f := fun y => t k * g y + p y) (fun y hy =>
      ((continuousAt_const.mul (hg y hy)).add (hball hy).2.2).continuousWithinAt)
  choose x hx hminx using hex
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hc.tendsto_subseq hx
  have hle (k : ℕ) : t k * g (x k) + p (x k) ≤ t k * f a := by
    have h : t k * g (x k) + p (x k) ≤ t k * g a + p a := hminx k hmem
    simpa only [ha, hga, add_zero] using h
  have hle' (k : ℕ) : g (x k) ≤ f a :=
    le_of_mul_le_mul_left ((le_add_of_nonneg_right (hn (x k))).trans (hle k)) (ht k)
  have htφ := ht0.comp hφ.tendsto_atTop
  have hgb := (hg b hb).tendsto.comp hlim
  have hpb : p b = 0 := by
    have h := le_of_tendsto_of_tendsto'
      ((htφ.mul hgb).add ((hball hb).2.2.tendsto.comp hlim))
      (htφ.mul_const (f a)) (fun k => hle (φ k))
    exact le_antisymm (by simpa using h) (hn b)
  have hba : b = a := by
    have h : f b + ‖b - a‖ ^ 2 ≤ f a := le_of_tendsto' hgb (fun k => hle' (φ k))
    have hs : ‖b - a‖ ^ 2 = 0 := by nlinarith [(hball hb).1 hpb]
    simpa [sub_eq_zero] using hs
  subst b
  refine ⟨x ∘ φ, t ∘ φ, hlim, htφ, fun k => ht _, ?_⟩
  filter_upwards [hlim.eventually (ball_mem_nhds a hr)] with k hk
  exact (hminx (φ k)).isLocalMin
    (mem_of_superset (isOpen_ball.mem_nhds hk) ball_subset_closedBall)

end VanishingPenalty
