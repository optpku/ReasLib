/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file, Xuanzhi Ren, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Cofinal
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose

/-!
# Limits at infinity on subsets of the real line

On cofinal and coinitial subsets of the real line, the usual epsilon criterion with a
real threshold characterizes convergence to a finite limit at positive and negative
infinity, respectively. These limits are unique. At positive infinity there is also a
sequential characterization, and eventual strict lower bounds characterize divergence
to positive infinity.

Taking reciprocals relates a right-hand limit at zero to a limit at positive infinity.
-/

@[expose] public section

open Filter
open scoped Topology

/-- Reindexing a positive-natural sequence along `Nat.succPNat` preserves convergence
from `atTop` to any target filter. -/
private theorem Filter.tendsto_pnat_atTop_iff_succPNat {β : Type*}
    {f : ℕ+ → β} {l : Filter β} :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
  have hmap := Filter.tendsto_map'_iff
    (f := f) (g := OrderIso.pnatIsoNat.symm) (x := atTop) (y := l)
  rw [OrderIso.pnatIsoNat.symm.map_atTop] at hmap
  simpa only [OrderIso.pnatIsoNat_symm_apply, Function.comp_def] using hmap

namespace Real

/-- On a cofinal real subtype, the ambient epsilon criterion is equivalent to convergence at positive infinity. -/
lemma tendsto_subtype_atTop_iff {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : IsCofinal S) :
    (∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε) ↔
      Tendsto f atTop (nhds L) := by
  have hcomap : comap (fun x : S => (x : ℝ)) atTop = (atTop : Filter S) :=
    Filter.comap_embedding_atTop (fun _ _ => Iff.rfl) (fun M => by
      obtain ⟨x, hxS, hx⟩ := hS M
      exact ⟨⟨x, hxS⟩, hx⟩)
  rw [← hcomap, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine Filter.mem_comap.2 ⟨Set.Ici M, Filter.mem_atTop M, ?_⟩
    intro x hx
    simpa [Real.dist_eq] using hM x hx
  · intro h ε hε
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 (h ε hε)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ht
    refine ⟨M, ?_⟩
    intro x hx
    simpa [Real.dist_eq] using hsub (hM (x : ℝ) hx)

/-- On a coinitial real subtype, the ambient epsilon criterion is equivalent to convergence at negative infinity. -/
lemma tendsto_subtype_atBot_iff {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : IsCoinitial S) :
    (∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L| < ε) ↔
      Tendsto f atBot (nhds L) := by
  have hcomap : comap (fun x : S => (x : ℝ)) atBot = (atBot : Filter S) :=
    Filter.comap_embedding_atBot (fun _ _ => Iff.rfl) (fun M => by
      obtain ⟨x, hxS, hx⟩ := hS M
      exact ⟨⟨x, hxS⟩, hx⟩)
  rw [← hcomap, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine Filter.mem_comap.2 ⟨Set.Iic M, Filter.mem_atBot M, ?_⟩
    intro x hx
    simpa [Real.dist_eq] using hM x hx
  · intro h ε hε
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 (h ε hε)
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 ht
    refine ⟨M, ?_⟩
    intro x hx
    simpa [Real.dist_eq] using hsub (hM (x : ℝ) hx)

/-- On a cofinal real subtype, two limits satisfying the ambient epsilon criterion at positive infinity are equal. -/
lemma tendsto_subtype_atTop_unique {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : IsCofinal S)
    (h₁ : ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L₁| < ε)
    (h₂ : ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L₂| < ε) : L₁ = L₂ := by
  have h₁' : Tendsto f atTop (nhds L₁) :=
    (tendsto_subtype_atTop_iff hS).1 h₁
  have h₂' : Tendsto f atTop (nhds L₂) :=
    (tendsto_subtype_atTop_iff hS).1 h₂
  have hcomap : comap (fun x : S => (x : ℝ)) atTop = (atTop : Filter S) :=
    Filter.comap_embedding_atTop (fun _ _ => Iff.rfl) (fun M => by
      obtain ⟨x, hxS, hx⟩ := hS M
      exact ⟨⟨x, hxS⟩, hx⟩)
  have hne : NeBot (atTop : Filter S) := by
    rw [← hcomap]
    refine Filter.comap_neBot ?_
    intro t ht
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ht
    obtain ⟨x, hxS, hx⟩ := hS M
    exact ⟨⟨x, hxS⟩, hM x hx⟩
  exact tendsto_nhds_unique' hne h₁' h₂'

/-- On a coinitial real subtype, two limits satisfying the ambient epsilon criterion at negative infinity are equal. -/
lemma tendsto_subtype_atBot_unique {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : IsCoinitial S)
    (h₁ : ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L₁| < ε)
    (h₂ : ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L₂| < ε) : L₁ = L₂ := by
  have h₁' : Tendsto f atBot (nhds L₁) :=
    (tendsto_subtype_atBot_iff hS).1 h₁
  have h₂' : Tendsto f atBot (nhds L₂) :=
    (tendsto_subtype_atBot_iff hS).1 h₂
  have hcomap : comap (fun x : S => (x : ℝ)) atBot = (atBot : Filter S) :=
    Filter.comap_embedding_atBot (fun _ _ => Iff.rfl) (fun M => by
      obtain ⟨x, hxS, hx⟩ := hS M
      exact ⟨⟨x, hxS⟩, hx⟩)
  have hne : NeBot (atBot : Filter S) := by
    rw [← hcomap]
    refine Filter.comap_neBot ?_
    intro t ht
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 ht
    obtain ⟨x, hxS, hx⟩ := hS M
    exact ⟨⟨x, hxS⟩, hM x hx⟩
  exact tendsto_nhds_unique' hne h₁' h₂'

/-- On a cofinal real subtype, the ambient epsilon criterion is equivalent to convergence along every sequence tending to positive infinity. -/
lemma tendsto_subtype_atTop_iff_seq_tendsto {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : IsCofinal S) :
    (∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε) ↔
      ∀ x : ℕ → S, Tendsto (fun n => (x n : ℝ)) atTop atTop →
        Tendsto (fun n => f (x n)) atTop (nhds L) := by
  constructor
  · intro hf x hx
    unfold Filter.Tendsto
    intro s hs
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨M, hM⟩ := hf ε εpos
    have hM_event : ∀ᶠ n : ℕ in atTop, M ≤ (x n : ℝ) :=
      (Filter.tendsto_atTop.1 hx) M
    have hball : ∀ᶠ n : ℕ in atTop, f (x n) ∈ Metric.ball L ε := by
      refine hM_event.mono ?_
      intro n hn
      have hlt : |f (x n) - L| < ε := hM (x n) hn
      simpa [Metric.mem_ball, Real.dist_eq] using hlt
    refine hball.mono ?_
    intro n hn
    exact hε hn
  · intro hseq
    classical
    by_contra hf
    push Not at hf
    obtain ⟨ε, εpos, hε⟩ := hf
    have hforall : ∀ n : ℕ, ∃ x : S, (n : ℝ) ≤ (x : ℝ) ∧ ε ≤ |f x - L| := by
      intro n
      simpa using hε (n : ℝ)
    choose x hx using hforall
    have hx_tendsto : Tendsto (fun n => (x n : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro M
      obtain ⟨N, hN⟩ := exists_nat_ge M
      have hNreal : M ≤ (N : ℝ) := by exact_mod_cast hN
      refine Filter.eventually_atTop.2 ?_
      refine ⟨N, ?_⟩
      intro n hn
      have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hMle : M ≤ (n : ℝ) := hNreal.trans hnreal
      have hle : (n : ℝ) ≤ (x n : ℝ) := (hx n).1
      exact hMle.trans hle
    have hx_far : ∀ n, ε ≤ |f (x n) - L| := fun n => (hx n).2
    have hlimit := hseq x hx_tendsto
    have hball := hlimit.eventually (Metric.ball_mem_nhds _ εpos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hball
    have hmem : f (x N) ∈ Metric.ball L ε := hN N (le_rfl)
    have hlt : dist (f (x N)) L < ε := by
      simpa [Metric.mem_ball] using hmem
    have hge : ε ≤ dist (f (x N)) L := by
      simpa [Real.dist_eq] using hx_far N
    exact (not_lt_of_ge hge) hlt

/-- On a cofinal real subtype, eventual strict bounds by ambient thresholds characterize divergence to positive infinity. -/
lemma tendsto_subtype_atTop_atTop_iff {S : Set ℝ} {f : S → ℝ}
    (hS : IsCofinal S) :
    (∀ N : ℝ, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → N < f x) ↔
      Tendsto f atTop (atTop : Filter ℝ) := by
  have hcomap : comap (fun x : S => (x : ℝ)) atTop = (atTop : Filter S) :=
    Filter.comap_embedding_atTop (fun _ _ => Iff.rfl) (fun M => by
      obtain ⟨x, hxS, hx⟩ := hS M
      exact ⟨⟨x, hxS⟩, hx⟩)
  rw [← hcomap]
  constructor
  · intro h
    refine Filter.tendsto_atTop.2 ?_
    intro N
    obtain ⟨M, hM⟩ := h N
    refine Filter.mem_comap.2 ⟨Set.Ici M, Filter.mem_atTop M, ?_⟩
    intro x hx
    exact le_of_lt (hM x hx)
  · intro h N
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 ((Filter.tendsto_atTop.1 h) (N + 1))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ht
    refine ⟨M, ?_⟩
    intro x hx
    have hle : N + 1 ≤ f x := hsub (hM (x : ℝ) hx)
    have hNlt : N < N + 1 := by linarith
    exact hNlt.trans_le hle

/-- A sequence eventually bounded below by a positive constant cannot converge to zero. -/
theorem not_tendsto_zero_of_eventually_ge_pos
    {lam : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlower : ∀ᶠ k in atTop, δ ≤ lam k) :
    ¬ Tendsto lam atTop (𝓝 0) := by
  intro hzero
  have hle : δ ≤ 0 := ge_of_tendsto hzero hlower
  exact (not_le_of_gt hδ) hle

/-- Multiplication by a positive scalar preserves convergence to zero from the right. -/
protected theorem Internal.tendsto_mul_right_nhdsGT_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) := by
  simp_rw [mul_comm _ R]
  exact tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hR).ge

/-- A map converges along the positive side of zero if and only if composing it with
reciprocal gives convergence to the same filter at positive infinity. -/
theorem tendsto_nhdsGT_zero_iff_comp_inv {α : Type*} (g : ℝ → α) {l : Filter α} :
    Tendsto g (𝓝[>] (0 : ℝ)) l ↔ Tendsto (fun t : ℝ => g t⁻¹) atTop l :=
  ⟨fun h => h.comp tendsto_inv_atTop_nhdsGT_zero,
    tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop⟩

end Real
