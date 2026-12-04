/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.WeakSemicontinuity
public import ReasLib.Analysis.Normed.Coercive
public import Mathlib.Analysis.Convex.Function
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The direct method in real Hilbert spaces

A coercive, sequentially weakly lower semicontinuous real objective attains its
minimum on any nonempty closed convex subset of a real Hilbert space. Coercivity
bounds a minimizing sequence, and the weak limit of a convergent subsequence
remains feasible and attains the infimum. Strict convexity on the feasible set
makes the minimizer unique.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

open Filter

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A weak sequential limit of points in a closed convex set remains in
that set. -/
private lemma mem_closedConvex_of_weakSeqTendsto {C : Set H} (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) {f : ℕ → H} {fStar : H} (hf : weakSeqTendsto f fStar)
    (hf_mem : ∀ n, f n ∈ C) : fStar ∈ C := by
  -- The weak limit lies in the weak closure of `C`, and closed convex sets are weakly closed.
  rw [weakSeqTendsto_iff] at hf
  have hlimit : toWeakSpace ℝ H fStar ∈ closure ((toWeakSpace ℝ H) '' C) := by
    exact mem_closure_of_tendsto hf (Filter.Eventually.of_forall fun n ↦ ⟨f n, hf_mem n, rfl⟩)
  have hclosure :
      closure ((toWeakSpace ℝ H) '' C) = (toWeakSpace ℝ H) '' C := by
    simpa [hC_closed.closure_eq] using (hC_convex.toWeakSpace_closure (𝕜 := ℝ)).symm
  rcases hclosure ▸ hlimit with ⟨x, hxC, hxEq⟩
  exact (toWeakSpace ℝ H).injective hxEq ▸ hxC

/-- On a real Hilbert space, if `J : H → ℝ` is sequentially weakly lower semicontinuous and coercive, and `C` is a
nonempty closed convex subset of `H`, then `J` attains a minimum on `C`. -/
public theorem exists_isMinOn_of_weakLowerSemicontinuous_of_coercive
    (J : H → ℝ) {C : Set H} (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (hJ_wlsc : weakLowerSemicontinuous J)
    (hJ_coercive : IsCoerciveRealFunction J) :
    ∃ fStar ∈ C, IsMinOn J C fStar := by
  rw [weakLowerSemicontinuous_iff] at hJ_wlsc
  have hImage_nonempty : (J '' C).Nonempty := by
    rcases hC_nonempty with ⟨x, hx⟩
    exact ⟨J x, ⟨x, hx, rfl⟩⟩
  have hImage_bddBelow : BddBelow (J '' C) := by
    by_contra hNot
    rw [not_bddBelow_iff] at hNot
    have hNegApprox : ∀ n : ℕ, ∃ x ∈ C, J x < -(n : ℝ) := by
      intro n
      rcases hNot (-(n : ℝ)) with ⟨y, hyImage, hyLt⟩
      rcases hyImage with ⟨x, hxC, rfl⟩
      exact ⟨x, hxC, hyLt⟩
    choose g hgMem hgLt using hNegApprox
    have hgJ_bdd : BddAbove (Set.range fun n ↦ J (g n)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      linarith [hgLt n]
    obtain ⟨R, hR⟩ :=
      exists_norm_le_of_coercive_of_bddAbove hJ_coercive hgJ_bdd
    obtain ⟨φ, hφ, gStar, hgWeak⟩ :=
      exists_strictMono_subseq_weakSeqTendsto_of_bounded ⟨R, hR⟩
    have hφge : ∀ n, n ≤ φ n := fun n => StrictMono.id_le hφ n
    have hRealBot : Tendsto (fun n ↦ J (g (φ n))) atTop atBot := by
      -- The negative sequence still tends to `-∞` after passing to the subsequence.
      refine tendsto_atBot.2 ?_
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge (-b)
      exact mem_atTop_sets.2 ⟨N, fun n hn => by
        have hNφ : (N : ℝ) ≤ φ n := by
          exact_mod_cast le_trans hn (hφge n)
        have hnegφ : -((φ n : ℝ)) ≤ b := by
          linarith
        exact (hgLt (φ n)).le.trans hnegφ⟩
    have hBot : Tendsto (fun n ↦ (J (g (φ n)) : EReal)) atTop (nhds ⊥) := by
      rw [EReal.tendsto_coe_nhds_bot_iff]
      exact hRealBot
    have hLiminf : Filter.liminf (fun n ↦ (J (g (φ n)) : EReal)) atTop = ⊥ :=
      Filter.Tendsto.liminf_eq hBot
    have hwlsc := hJ_wlsc hgWeak
    simpa [hLiminf] using hwlsc
  let m : ℝ := sInf (J '' C)
  have hApprox : ∀ n : ℕ, ∃ x ∈ C, J x < m + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < n + 1 := by
      exact_mod_cast Nat.succ_pos n
    have hlt : m < m + 1 / (n + 1 : ℝ) := by
      have hpos' : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.mpr hpos
      linarith
    rcases exists_lt_of_csInf_lt hImage_nonempty hlt with ⟨y, hyImage, hyLt⟩
    rcases hyImage with ⟨x, hxC, rfl⟩
    exact ⟨x, hxC, hyLt⟩
  choose f hfC hfLt using hApprox
  have hSeq_bddAbove : BddAbove (Set.range fun n ↦ J (f n)) := by
    refine ⟨m + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle : (1 : ℝ) ≤ n + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv : 1 / (n + 1 : ℝ) ≤ 1 := by
      simpa using
        (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by positivity) hle :
          1 / (n + 1 : ℝ) ≤ 1 / (1 : ℝ))
    linarith [hfLt n]
  obtain ⟨R, hR⟩ :=
    exists_norm_le_of_coercive_of_bddAbove hJ_coercive hSeq_bddAbove
  obtain ⟨φ, hφ, fStar, hfWeak⟩ :=
    exists_strictMono_subseq_weakSeqTendsto_of_bounded ⟨R, hR⟩
  have hfStar_mem : fStar ∈ C :=
    mem_closedConvex_of_weakSeqTendsto hC_closed hC_convex hfWeak
      (fun n ↦ hfC (φ n))
  have hm_le : ∀ n, m ≤ J (f n) := by
    intro n
    exact csInf_le hImage_bddBelow ⟨f n, hfC n, rfl⟩
  have hφge : ∀ n, n ≤ φ n := fun n => StrictMono.id_le hφ n
  have hSubseqUpper : ∀ n, J (f (φ n)) ≤ m + 1 / (n + 1 : ℝ) := by
    intro n
    have hle : (n + 1 : ℝ) ≤ φ n + 1 := by
      exact_mod_cast Nat.succ_le_succ (hφge n)
    have hdiv : 1 / (φ n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      simpa using
        (one_div_le_one_div_of_le
          (show (0 : ℝ) < n + 1 by exact_mod_cast Nat.succ_pos n) hle :
          1 / (φ n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ))
    linarith [hfLt (φ n), hdiv]
  have hSubseqTendsto : Tendsto (fun n ↦ J (f (φ n))) atTop (nhds m) := by
    -- We squeeze the subsequence values between `m` and `m + 1 / (n + 1)`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => hm_le (φ n)) hSubseqUpper
    simpa using
      tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0))
  have hSubseqTendstoEReal :
      Tendsto (fun n ↦ (J (f (φ n)) : EReal)) atTop (nhds (m : EReal)) := by
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hSubseqTendsto
  have hLiminf : Filter.liminf (fun n ↦ (J (f (φ n)) : EReal)) atTop = m :=
    Filter.Tendsto.liminf_eq hSubseqTendstoEReal
  have hMinVal : J fStar ≤ m := by
    have hwlsc := hJ_wlsc hfWeak
    simpa [hLiminf] using hwlsc
  refine ⟨fStar, hfStar_mem, ?_⟩
  intro x hx
  exact hMinVal.trans (csInf_le hImage_bddBelow ⟨x, hx, rfl⟩)

namespace IsMinOn

/-- A sequentially weakly lower semicontinuous coercive real-valued function on a real
Hilbert space has a unique minimizer on a nonempty closed convex set on which it is
strictly convex. -/
public theorem existsUnique_of_weakLowerSemicontinuous_of_coercive
    (J : H → ℝ) {C : Set H} (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (hJ_wlsc : weakLowerSemicontinuous J)
    (hJ_coercive : IsCoerciveRealFunction J) (hJ_strict : StrictConvexOn ℝ C J) :
    ∃! fStar, fStar ∈ C ∧ IsMinOn J C fStar := by
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    exists_isMinOn_of_weakLowerSemicontinuous_of_coercive
      J hC_nonempty hC_closed hC_convex hJ_wlsc hJ_coercive
  refine ⟨fStar, ⟨hfStar_mem, hfStar_min⟩, ?_⟩
  intro g hg
  exact hJ_strict.eq_of_isMinOn hg.2 hfStar_min hg.1 hfStar_mem

end IsMinOn
