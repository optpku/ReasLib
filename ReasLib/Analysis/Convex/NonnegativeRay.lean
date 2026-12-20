/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex functions on the nonnegative ray

A convex profile with closed epigraph and a finite value at a positive
argument has value above `⊥` at zero. Closedness of the epigraph also gives
lower semicontinuity on the ray, which ensures that a finite supremum of
a nonempty real sublevel belongs to that sublevel. For a monotone convex
profile, a strict increase above the value at zero gives upper boundedness
of real sublevels. Convexity and a finite value at a positive argument
ensure a positive point in each real sublevel strictly above the value
at zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Topology
open Filter

/-- A convex function on `t ≥ 0` with closed epigraph cannot take value `⊥` at `0`
if it is finite somewhere on the positive ray. -/
lemma g0_ne_bot_of_convex_closed_and_exists_finite_nonneg {g : EReal → EReal}
    (hg_conv :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal))))
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) :
    g (0 : EReal) ≠ ⊥ := by
  classical
  by_contra h0
  rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
  let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
  have hconv : Convex ℝ (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
    exact convex_epigraph_of_convexFunctionOn
      (S := S) (f := fun t : Fin 1 → ℝ => g (t 0 : EReal)) hg_conv
  let tζ : Fin 1 → ℝ := fun _ => ζ
  have htζS : tζ ∈ S := by
    simp [S, hζpos.le, tζ]
  have h0S : (0 : Fin 1 → ℝ) ∈ S := by
    simp [S]
  have h0epi : ∀ μ : ℝ, (0, μ) ∈ epigraph (S := S) (fun t => g (t 0 : EReal)) := by
    intro μ
    refine ⟨h0S, ?_⟩
    simp [h0]
  set r : ℝ := (g (ζ : EReal)).toReal
  have hco : (r : EReal) = g (ζ : EReal) := by
    simpa [r] using (EReal.coe_toReal (x := g (ζ : EReal)) hζtop hζbot)
  have htζepi : (tζ, r) ∈ epigraph (S := S) (fun t => g (t 0 : EReal)) := by
    refine ⟨htζS, ?_⟩
    simp [tζ, hco]
  have hmem :
      ∀ n : ℕ, ∀ μ : ℝ,
        ((fun _ : Fin 1 => ((ζ : ℝ) * ((n : ℝ) / (n + 1)))), μ) ∈
          epigraph (S := S) (fun t => g (t 0 : EReal)) := by
    intro n μ
    set t : ℝ := (n : ℝ) / (n + 1)
    have ht0 : 0 ≤ t := by
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      exact div_nonneg hn (le_of_lt hpos)
    have ht1 : t ≤ 1 := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      exact (div_le_iff₀ hpos).2 (by nlinarith)
    have hsum : (1 - t) + t = (1 : ℝ) := by ring
    have h1t0 : 0 ≤ (1 - t) := by linarith
    have ht1' : t < 1 := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      exact (div_lt_iff₀ hpos).2 (by nlinarith)
    have h1t_ne : (1 - t) ≠ 0 := by linarith
    set μ0 : ℝ := (μ - t * r) / (1 - t)
    have hconv_mem :
        (1 - t) • (0, μ0) + t • (tζ, r) ∈
          epigraph (S := S) (fun t => g (t 0 : EReal)) :=
      hconv (h0epi μ0) htζepi h1t0 ht0 hsum
    have hμ : (1 - t) * μ0 + t * r = μ := by
      have h1t_ne' : (1 - t) ≠ 0 := h1t_ne
      calc
        (1 - t) * μ0 + t * r =
            (1 - t) * ((μ - t * r) / (1 - t)) + t * r := by
          simp [μ0]
        _ = μ - t * r + t * r := by
          field_simp [h1t_ne']
        _ = μ := by ring
    have hcomb1 : t • tζ = (fun _ : Fin 1 => (ζ : ℝ) * t) := by
      ext i
      simp [tζ, smul_eq_mul, mul_comm]
    have hcomb2 : (1 - t) * μ0 + t * r = μ := hμ
    simpa [hcomb1, hcomb2] using hconv_mem
  have hle_all : ∀ μ : ℝ, g (ζ : EReal) ≤ (μ : EReal) := by
    intro μ
    have htendsto_real :
        Tendsto (fun n : ℕ => (ζ : ℝ) * ((n : ℝ) / (n + 1)))
          atTop (𝓝 ((ζ : ℝ) * (1 : ℝ))) := by
      have ht :
          Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (x := (1 : ℝ)))
      exact (tendsto_const_nhds.mul ht)
    have hlim :
        Tendsto
          (fun n : ℕ =>
            ((fun _ : Fin 1 => (ζ : ℝ) * ((n : ℝ) / (n + 1))), μ))
          atTop (𝓝 (tζ, μ)) := by
      have hfst : Tendsto
          (fun n : ℕ => (fun _ : Fin 1 => (ζ : ℝ) * ((n : ℝ) / (n + 1))))
          atTop (𝓝 tζ) := by
        refine (tendsto_pi_nhds.2 ?_)
        intro i
        have htendsto_real' :
            Tendsto (fun n : ℕ => (ζ : ℝ) * ((n : ℝ) / (n + 1))) atTop (𝓝 (ζ : ℝ)) := by
          simpa using htendsto_real
        simpa [tζ] using htendsto_real'
      have hsnd : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ) := tendsto_const_nhds
      have hprod :
          Tendsto
            (fun n : ℕ =>
              ((fun _ : Fin 1 => (ζ : ℝ) * ((n : ℝ) / (n + 1))), μ))
            atTop (𝓝 tζ ×ˢ 𝓝 μ) :=
        (Filter.Tendsto.prodMk hfst hsnd)
      simpa [nhds_prod_eq] using hprod
    have hmem_eventually :
        ∀ᶠ n in atTop,
          (fun n : ℕ =>
            ((fun _ : Fin 1 => (ζ : ℝ) * ((n : ℝ) / (n + 1))), μ)) n ∈
            epigraph (S := S) (fun t => g (t 0 : EReal)) :=
      Eventually.of_forall (fun n => hmem n μ)
    have hlimit :
        (tζ, μ) ∈ epigraph (S := S) (fun t => g (t 0 : EReal)) :=
      hg_closed.mem_of_tendsto hlim hmem_eventually
    exact hlimit.2
  set μ' : ℝ := r - 1
  have hlt : ((μ' : ℝ) : EReal) < g (ζ : EReal) := by
    have hlt' : (μ' : ℝ) < r := by
      simp [μ']
    have hlt'' : ((μ' : ℝ) : EReal) < (r : EReal) := by
      exact (EReal.coe_lt_coe_iff).2 hlt'
    simpa [hco] using hlt''
  have hle : g (ζ : EReal) ≤ (μ' : EReal) := hle_all μ'
  exact (not_lt_of_ge hle) hlt

/-- A monotone function is never `⊥` on nonnegative inputs once `g 0 ≠ ⊥`. -/
lemma monotone_ne_bot_of_nonneg {g : EReal → EReal} (hg_mono : Monotone g)
    (h0 : g (0 : EReal) ≠ ⊥) :
    ∀ t : EReal, (0 : EReal) ≤ t → g t ≠ ⊥ := by
  intro t ht hbot
  have hle : g (0 : EReal) ≤ g t := hg_mono ht
  have : g (0 : EReal) ≤ (⊥ : EReal) := by simpa [hbot] using hle
  exact h0 (le_bot_iff.mp this)

/-- Closed epigraph on the nonnegative ray gives lower semicontinuity on that ray. -/
lemma lscOn_g_nonneg_of_isClosed_epigraph {g : EReal → EReal}
    (hg_closed :
      IsClosed
        (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)))) :
    LowerSemicontinuousOn (fun t : Fin 1 → ℝ => g (t 0 : EReal)) {t : Fin 1 → ℝ | 0 ≤ t 0} := by
  classical
  let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
  let fS : (Fin 1 → ℝ) → EReal := fun t => if 0 ≤ t 0 then g (t 0 : EReal) else ⊤
  have hset :
      epigraph (S := (Set.univ : Set (Fin 1 → ℝ))) fS =
        epigraph (S := S) (fun t => g (t 0 : EReal)) := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      have hp' : fS p.1 ≤ (p.2 : EReal) := hp.2
      by_cases h0 : 0 ≤ p.1 0
      · have hp'' := hp'
        simp [fS, h0] at hp''
        have hle : g (p.1 0 : EReal) ≤ (p.2 : EReal) := hp''
        have hpS : p.1 ∈ S := h0
        exact epigraph_mem_of_le_aux
          (S := S) (f := fun t : Fin 1 → ℝ => g (t 0 : EReal)) (x := p.1) (μ := p.2) hpS hle
      · have htop : (⊤ : EReal) ≤ (p.2 : EReal) := by
          have hp'' := hp'
          simp [fS, h0] at hp''
        exact (not_top_le_coe p.2 htop).elim
    · rintro ⟨hp0, hpμ⟩
      have h0 : (0 : ℝ) ≤ p.1 (0 : Fin 1) := hp0
      refine ⟨by exact Set.mem_univ (α := Fin 1 → ℝ) p.1, ?_⟩
      simpa [fS, h0] using hpμ
  have hclosed_univ :
      IsClosed (epigraph (S := (Set.univ : Set (Fin 1 → ℝ))) fS) := by
    simpa [hset, S] using hg_closed
  have hsub : ∀ α : ℝ, IsClosed {x | fS x ≤ (α : EReal)} :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (f := fS)).2.mpr hclosed_univ
  have hls : LowerSemicontinuous fS :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets fS).2 hsub
  have hls_on : LowerSemicontinuousOn fS S := hls.lowerSemicontinuousOn S
  have hEq : Set.EqOn fS (fun t => g (t 0 : EReal)) S := by
    intro t ht
    have ht' : 0 ≤ t 0 := by simpa [S] using ht
    simp [fS, ht']
  intro t ht
  have ht' : LowerSemicontinuousWithinAt fS S t := hls_on t ht
  have hEqEv :
      fS =ᶠ[𝓝[S] t] fun t => g (t 0 : EReal) :=
    hEq.eventuallyEq_nhdsWithin
  exact ht'.congr_of_eventuallyEq ht hEqEv

/-- Lower semicontinuity on `t ≥ 0` makes the `sSup` cutoff attainable. -/
lemma g_le_csSup_of_lscOn_nonneg {g : EReal → EReal}
    (hlsc :
      LowerSemicontinuousOn (fun t : Fin 1 → ℝ => g (t 0 : EReal)) {t : Fin 1 → ℝ | 0 ≤ t 0})
    {α : ℝ} (h0α : g (0 : EReal) ≤ (α : EReal))
    (hA_bdd : BddAbove {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)}) :
    g ((sSup {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)} : ℝ) : EReal) ≤ (α : EReal) := by
  classical
  let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)}
  have hA_nonempty : A.Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨le_rfl, h0α⟩
  let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
  let f : (Fin 1 → ℝ) → EReal := fun t => g (t 0 : EReal)
  have hSclosed : IsClosed S := by
    have hcont' : Continuous fun t : Fin 1 → ℝ => t 0 := continuous_apply (0 : Fin 1)
    simpa [S, Set.preimage] using (isClosed_Ici (a := (0 : ℝ))).preimage hcont'
  have hclosedB : IsClosed (S ∩ f ⁻¹' Set.Iic (α : EReal)) := by
    rcases
        (lowerSemicontinuousOn_iff_preimage_Iic (f := f) (s := S)).1 hlsc (α : EReal) with
      ⟨v, hv_closed, hEq⟩
    simpa [hEq] using hSclosed.inter hv_closed
  let ι : ℝ → (Fin 1 → ℝ) := fun s _ => s
  have hcontι : Continuous ι := by
    refine continuous_pi ?_
    intro i
    change Continuous (fun s : ℝ => s)
    exact continuous_id
  have hpre :
      A = ι ⁻¹' (S ∩ f ⁻¹' Set.Iic (α : EReal)) := by
    ext s
    constructor
    · intro hs
      rcases hs with ⟨hs0, hsα⟩
      have hS : ι s ∈ S := by
        simpa [S, ι] using hs0
      have hF : f (ι s) ≤ (α : EReal) := by
        simpa [f, ι] using hsα
      exact ⟨hS, hF⟩
    · intro hs
      rcases hs with ⟨hsS, hsα⟩
      have hs0 : 0 ≤ s := by
        simpa [S, ι] using hsS
      have hsα' : g (s : EReal) ≤ (α : EReal) := by
        simpa [f, ι] using hsα
      exact ⟨hs0, hsα'⟩
  have hclosedA : IsClosed A := by
    have : IsClosed (ι ⁻¹' (S ∩ f ⁻¹' Set.Iic (α : EReal))) :=
      hclosedB.preimage hcontι
    simpa [hpre] using this
  have hmem : sSup A ∈ A := hclosedA.csSup_mem hA_nonempty hA_bdd
  simpa [A] using hmem.2

/-- A monotone extended-real profile convex on the nonnegative real ray has bounded
real sublevels above its value at zero if it strictly increases from zero at some positive point. -/
lemma bddAbove_raySublevel_of_strict {g : EReal → EReal}
    (hg_mono : Monotone g)
    (hg_conv : ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)))
    (hstrict : ∃ s : ℝ, 0 < s ∧ g (0 : EReal) < g (s : EReal)) {αr : ℝ}
    (hα0 : g (0 : EReal) < (αr : EReal)) :
    BddAbove {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (αr : EReal)} := by
  classical
  rcases hstrict with ⟨s0, hs0pos, hs0lt⟩
  let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
  have hconv :
      Convex ℝ (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
    exact convex_epigraph_of_convexFunctionOn (S := S) (f := fun t => g (t 0 : EReal)) hg_conv
  by_cases hs0top : g (s0 : EReal) = ⊤
  ·
    refine ⟨s0, ?_⟩
    intro s hs
    rcases hs with ⟨hs0, hsle⟩
    by_contra hgt
    have hle : (s0 : EReal) ≤ (s : EReal) := by
      exact_mod_cast (le_of_lt (lt_of_not_ge hgt))
    have hgs : g (s0 : EReal) ≤ g (s : EReal) := hg_mono hle
    have htop_le : (⊤ : EReal) ≤ (αr : EReal) := by
      calc
        (⊤ : EReal) ≤ g (s0 : EReal) := by
          simp [hs0top]
        _ ≤ (αr : EReal) := hgs.trans hsle
    exact (not_top_le_coe αr) htop_le
  ·
    have hs0ne_top : g (s0 : EReal) ≠ ⊤ := hs0top
    by_cases h0bot : g (0 : EReal) = ⊥
    ·
      have hs0ne_bot : g (s0 : EReal) ≠ ⊥ := by
        have : (⊥ : EReal) < g (s0 : EReal) := lt_of_le_of_lt bot_le hs0lt
        exact ne_of_gt this
      set r0 : ℝ := (g (s0 : EReal)).toReal
      have hr0 : g (s0 : EReal) = (r0 : EReal) := by
        simpa [r0] using
          (EReal.coe_toReal (x := g (s0 : EReal)) hs0ne_top hs0ne_bot).symm
      refine ⟨s0, ?_⟩
      intro s hs
      rcases hs with ⟨hs0, hsle⟩
      by_contra hgt
      have hspos : 0 < s := lt_trans hs0pos (lt_of_not_ge hgt)
      set t : ℝ := s0 / s
      have ht0 : 0 < t := by
        exact div_pos hs0pos hspos
      have ht1 : t < 1 := by
        have hlt : s0 < s := lt_of_not_ge hgt
        have hlt' : s0 / s < 1 := by
          exact (div_lt_one (by linarith [hspos])).2 hlt
        simpa [t] using hlt'
      have ht1ne : 1 - t ≠ 0 := by linarith
      set μ : ℝ := (r0 - 1 - t * αr) / (1 - t)
      have hμ : g (0 : EReal) ≤ (μ : EReal) := by
        simp [h0bot]
      let x : Fin 1 → ℝ := fun _ => 0
      let y : Fin 1 → ℝ := fun _ => s
      have hxS : x ∈ S := by simp [S, x]
      have hyS : y ∈ S := by
        simp [S, y, hs0]
      have hineq :=
        epigraph_combo_ineq_aux (S := S) (f := fun t => g (t 0 : EReal))
          (x := x) (y := y) (μ := μ) (v := αr) (t := t)
          hconv hxS hyS hμ hsle (le_of_lt ht0) (le_of_lt ht1)
      have hcomb : (1 - t) * μ + t * αr = r0 - 1 := by
        have hμ_def : (1 - t) * μ = r0 - 1 - t * αr := by
          dsimp [μ]
          field_simp [ht1ne]
        calc
          (1 - t) * μ + t * αr = (r0 - 1 - t * αr) + t * αr := by simp [hμ_def]
          _ = r0 - 1 := by ring
      have hts : t * s = s0 := by
        have hs_ne : s ≠ 0 := by linarith [hspos]
        calc
          t * s = (s0 / s) * s := by rfl
          _ = s0 := by field_simp [hs_ne]
      have hineq' :
          g (s0 : EReal) ≤ ((r0 - 1 : ℝ) : EReal) := by
        have hineq' :
            g (((1 - t) • x + t • y) 0 : EReal) ≤
              (((1 - t) * μ + t * αr : ℝ) : EReal) := by
          simpa using hineq
        have hineq'' :
            g (s0 : EReal) ≤ (((1 - t) * μ + t * αr : ℝ) : EReal) := by
          simpa [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hts] using hineq'
        simpa [hcomb] using hineq''
      have hcontr : (r0 : EReal) ≤ ((r0 - 1 : ℝ) : EReal) := by
        simpa [hr0] using hineq'
      have hcontr' : r0 ≤ r0 - 1 := (EReal.coe_le_coe_iff).1 hcontr
      linarith
    ·
      have h0top : g (0 : EReal) ≠ ⊤ := by
        exact ne_of_lt (lt_of_lt_of_le hα0 le_top)
      set r0 : ℝ := (g (0 : EReal)).toReal
      have hr0 : g (0 : EReal) = (r0 : EReal) := by
        simpa [r0] using
          (EReal.coe_toReal (x := g (0 : EReal)) h0top h0bot).symm
      have hs0ne_bot : g (s0 : EReal) ≠ ⊥ := by
        have : (⊥ : EReal) < g (s0 : EReal) := lt_of_le_of_lt bot_le hs0lt
        exact ne_of_gt this
      set r1 : ℝ := (g (s0 : EReal)).toReal
      have hr1 : g (s0 : EReal) = (r1 : EReal) := by
        simpa [r1] using
          (EReal.coe_toReal (x := g (s0 : EReal)) hs0ne_top hs0ne_bot).symm
      have hr0_lt : r0 < αr := by
        have : (r0 : EReal) < (αr : EReal) := by simpa [hr0] using hα0
        exact (EReal.coe_lt_coe_iff).1 this
      have hr1_gt : r0 < r1 := by
        have : (r0 : EReal) < (r1 : EReal) := by simpa [hr0, hr1] using hs0lt
        exact (EReal.coe_lt_coe_iff).1 this
      have hden_pos : 0 < r1 - r0 := by linarith [hr1_gt]
      by_cases hs0_le : g (s0 : EReal) ≤ (αr : EReal)
      ·
        set B : ℝ := s0 * (αr - r0) / (r1 - r0)
        have hnum_ge : r1 - r0 ≤ αr - r0 := by
          have : (r1 : EReal) ≤ (αr : EReal) := by simpa [hr1] using hs0_le
          have : r1 ≤ αr := (EReal.coe_le_coe_iff).1 this
          linarith
        have hratio_ge : 1 ≤ (αr - r0) / (r1 - r0) := by
          have hpos : 0 < r1 - r0 := hden_pos
          exact (one_le_div hpos).2 hnum_ge
        have hB_ge : s0 ≤ B := by
          have hs0pos' : 0 ≤ s0 := le_of_lt hs0pos
          have hmul := mul_le_mul_of_nonneg_left hratio_ge hs0pos'
          simpa [B, mul_div_assoc] using hmul
        refine ⟨B, ?_⟩
        intro s hs
        rcases hs with ⟨hs0, hsle⟩
        by_cases hle : s ≤ s0
        · exact hle.trans hB_ge
        ·
          have hspos : 0 < s := lt_trans hs0pos (lt_of_not_ge hle)
          set t : ℝ := s0 / s
          have ht0 : 0 < t := div_pos hs0pos hspos
          have ht1 : t < 1 := by
            have hlt : s0 < s := lt_of_not_ge hle
            have hlt' : s0 / s < 1 := by
              exact (div_lt_one (by linarith [hspos])).2 hlt
            simpa [t] using hlt'
          let x : Fin 1 → ℝ := fun _ => 0
          let y : Fin 1 → ℝ := fun _ => s
          have hxS : x ∈ S := by simp [S, x]
          have hyS : y ∈ S := by simp [S, y, hs0]
          have hineq :=
            epigraph_combo_ineq_aux (S := S) (f := fun t => g (t 0 : EReal))
              (x := x) (y := y) (μ := r0) (v := αr) (t := t)
            hconv hxS hyS (by simp [x, hr0]) hsle (le_of_lt ht0) (le_of_lt ht1)
          have hts : t * s = s0 := by
            have hs_ne : s ≠ 0 := by linarith [hspos]
            calc
              t * s = (s0 / s) * s := by rfl
              _ = s0 := by field_simp [hs_ne]
          have hineq' :
              g (s0 : EReal) ≤ (((1 - t) * r0 + t * αr : ℝ) : EReal) := by
            have hineq' :
                g (((1 - t) • x + t • y) 0 : EReal) ≤
                  (((1 - t) * r0 + t * αr : ℝ) : EReal) := by
              simpa using hineq
            simpa [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hts] using hineq'
          have hineq_real : r1 ≤ (1 - t) * r0 + t * αr := by
            have : (r1 : EReal) ≤ ((1 - t) * r0 + t * αr : ℝ) := by
              simpa [hr1] using hineq'
            exact (EReal.coe_le_coe_iff).1 this
          have hineq_real' : r1 - r0 ≤ t * (αr - r0) := by
            nlinarith [hineq_real]
          have hineq_real'' :
              (r1 - r0) / (αr - r0) ≤ t := by
            have hpos : 0 < αr - r0 := by linarith [hr0_lt]
            exact (div_le_iff₀ hpos).2 hineq_real'
          have hs_le : s ≤ B := by
            have hs_pos : 0 < s := hspos
            have hs_pos' : 0 ≤ s := le_of_lt hs_pos
            have hpos : 0 < (r1 - r0) / (αr - r0) := by
              have hpos1 : 0 < r1 - r0 := hden_pos
              have hpos2 : 0 < αr - r0 := by linarith [hr0_lt]
              exact div_pos hpos1 hpos2
            have hs_le' : (r1 - r0) / (αr - r0) * s ≤ s0 := by
              have hmul := mul_le_mul_of_nonneg_right hineq_real'' hs_pos'
              have hs0' : (s0 / s) * s = s0 := by
                have hs_ne : s ≠ 0 := by linarith [hs_pos]
                field_simp [hs_ne]
              simpa [t, hs0'] using hmul
            have hs_le'' : s ≤ s0 / ((r1 - r0) / (αr - r0)) := by
              have hpos' : 0 < (r1 - r0) / (αr - r0) := hpos
              have : s * ((r1 - r0) / (αr - r0)) ≤ s0 := by
                simpa [mul_comm] using hs_le'
              exact (le_div_iff₀ hpos').2 this
            have hB : s0 / ((r1 - r0) / (αr - r0)) = B := by
              have hpos' : (r1 - r0) / (αr - r0) ≠ 0 := by
                exact ne_of_gt hpos
              simp [B]
              field_simp [hpos']
            simpa [hB] using hs_le''
          exact hs_le
      ·
        refine ⟨s0, ?_⟩
        intro s hs
        rcases hs with ⟨hs0, hsle⟩
        by_contra hgt
        have hle : (s0 : EReal) ≤ (s : EReal) := by
          exact_mod_cast (le_of_lt (lt_of_not_ge hgt))
        have hgs : g (s0 : EReal) ≤ g (s : EReal) := hg_mono hle
        have hbound : g (s0 : EReal) ≤ (αr : EReal) := hgs.trans hsle
        have hgtα : (αr : EReal) < g (s0 : EReal) := lt_of_not_ge hs0_le
        exact (not_le_of_gt hgtα) hbound

/-- The sublevel at a real cutoff strictly above `g 0` contains a positive real if `g` is
convex on the nonnegative real ray and finite at some positive real. -/
lemma exists_pos_mem_raySublevel_of_finite {g : EReal → EReal}
    (hg_conv : ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)))
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) {αr : ℝ}
    (hα0 : g (0 : EReal) < (αr : EReal)) :
    ∃ s : ℝ, 0 < s ∧ g (s : EReal) ≤ (αr : EReal) := by
  classical
  rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
  let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
  have hconv :
      Convex ℝ (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
    exact convex_epigraph_of_convexFunctionOn (S := S) (f := fun t => g (t 0 : EReal)) hg_conv
  let x : Fin 1 → ℝ := fun _ => 0
  let y : Fin 1 → ℝ := fun _ => ζ
  have hxS : x ∈ S := by simp [S, x]
  have hyS : y ∈ S := by
    simp [S, y, hζpos.le]
  set r1 : ℝ := (g (ζ : EReal)).toReal
  have hr1 : g (ζ : EReal) = (r1 : EReal) := by
    simpa [r1] using (EReal.coe_toReal (x := g (ζ : EReal)) hζtop hζbot).symm
  by_cases h0bot : g (0 : EReal) = ⊥
  ·
    set μ : ℝ := 2 * αr - r1
    have hμ : g (0 : EReal) ≤ (μ : EReal) := by
      simp [h0bot]
    have hv : g (ζ : EReal) ≤ (r1 : EReal) := by
      simp [hr1]
    have hineq :=
      epigraph_combo_ineq_aux (S := S) (f := fun t => g (t 0 : EReal))
        (x := x) (y := y) (μ := μ) (v := r1) (t := (1 / 2 : ℝ))
        hconv hxS hyS hμ hv (by norm_num) (by norm_num)
    have hcomb : (1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * r1 = αr := by
      simp [μ]
      ring_nf
    have hcomb' :
        (((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * r1 : ℝ) : EReal) = (αr : EReal) := by
      exact_mod_cast hcomb
    have hle :
        g (((1 / 2 : ℝ) * ζ : ℝ) : EReal) ≤ (αr : EReal) := by
      have hineq' :
          g (((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) 0 : EReal) ≤
            (((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * r1 : ℝ) : EReal) := by
        simpa using hineq
      have hineq'' :
          g (((1 / 2 : ℝ) * ζ : ℝ) : EReal) ≤
            (((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * r1 : ℝ) : EReal) := by
        simpa [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hineq'
      calc
        g (((1 / 2 : ℝ) * ζ : ℝ) : EReal) ≤
            (((1 - (1 / 2 : ℝ)) * μ + (1 / 2 : ℝ) * r1 : ℝ) : EReal) := hineq''
        _ = (αr : EReal) := hcomb'
    exact ⟨(1 / 2 : ℝ) * ζ, by nlinarith [hζpos], hle⟩
  ·
    have h0top : g (0 : EReal) ≠ ⊤ := by
      exact ne_of_lt (lt_of_lt_of_le hα0 le_top)
    set r0 : ℝ := (g (0 : EReal)).toReal
    have hr0 : g (0 : EReal) = (r0 : EReal) := by
      simpa [r0] using (EReal.coe_toReal (x := g (0 : EReal)) h0top h0bot).symm
    by_cases hle : g (ζ : EReal) ≤ (αr : EReal)
    · exact ⟨ζ, hζpos, hle⟩
    ·
      have hr0_lt : r0 < αr := by
        have : (r0 : EReal) < (αr : EReal) := by simpa [hr0] using hα0
        exact (EReal.coe_lt_coe_iff).1 this
      have hr1_gt : αr < r1 := by
        have : (αr : EReal) < (r1 : EReal) := by
          simpa [hr1] using (lt_of_not_ge hle)
        exact (EReal.coe_lt_coe_iff).1 this
      have hden_pos : 0 < r1 - r0 := by linarith [hr0_lt, hr1_gt]
      set t : ℝ := (αr - r0) / (r1 - r0)
      have ht0 : 0 < t := by
        exact div_pos (by linarith [hr0_lt]) hden_pos
      have ht1 : t < 1 := by
        have hnum_lt : αr - r0 < r1 - r0 := by linarith [hr1_gt]
        exact (div_lt_one hden_pos).2 hnum_lt
      have hμ : g (0 : EReal) ≤ (r0 : EReal) := by
        simp [hr0]
      have hv : g (ζ : EReal) ≤ (r1 : EReal) := by
        simp [hr1]
      have hineq :=
        epigraph_combo_ineq_aux (S := S) (f := fun t => g (t 0 : EReal))
          hconv hxS hyS hμ hv (le_of_lt ht0) (le_of_lt ht1)
      have hcomb : (1 - t) * r0 + t * r1 = αr := by
        have ht : t * (r1 - r0) = αr - r0 := by
          have hne : r1 - r0 ≠ 0 := by linarith [hden_pos]
          calc
            t * (r1 - r0) = ((αr - r0) / (r1 - r0)) * (r1 - r0) := by rfl
            _ = αr - r0 := by field_simp [hne]
        calc
          (1 - t) * r0 + t * r1 = r0 + t * (r1 - r0) := by ring
          _ = r0 + (αr - r0) := by simp [ht]
          _ = αr := by ring
      have hle :
          g ((t * ζ : ℝ) : EReal) ≤ (αr : EReal) := by
        have hineq' :
            g (((1 - t) • x + t • y) 0 : EReal) ≤
              (((1 - t) * r0 + t * r1 : ℝ) : EReal) := by
          simpa using hineq
        have hineq'' :
            g ((t * ζ : ℝ) : EReal) ≤
              (((1 - t) * r0 + t * r1 : ℝ) : EReal) := by
          simpa [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hineq'
        simpa [hcomb] using hineq''
      exact ⟨t * ζ, mul_pos ht0 hζpos, hle⟩
