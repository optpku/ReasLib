/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeDescent
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Recovery
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Data.EReal.FiniteSum

/-!
# Cluster points of composite alternating minimization

For a smooth term plus a block-separable penalty, an exact cyclic sweep
minimizes each block with the other blocks fixed at their current values.
The product structure of the effective domain lets a fixed feasible block
competitor be used along a sequence of intermediate sweep states.

Under the composite model assumptions, bounded real sublevel sets and
uniqueness of the block minimizers imply that each cluster point of a
trajectory from a feasible point is a coordinatewise minimum.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

open Filter
open scoped BigOperators Topology

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

namespace AlternatingMinimization

variable (f : ((i : Fin p) → Ei i) → EReal)
variable (g : (i : Fin p) → Ei i → EReal)
variable (x : ℕ → (i : Fin p) → Ei i)

/-- At each stage of a composite sweep, some strict subsequence of the iterates and their prefix
states converges to the cluster point, whose earlier blocks minimize the fixed-base slices.
The product effective domain lets a fixed feasible block competitor follow the moving prefixes. -/
private lemma alternating_minimization_composite_prefix_state_stage_induction
    [ProperSpace ((i : Fin p) → Ei i)]
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    (hclosed : LowerSemicontinuous (f + separableSum g))
    (hcont : ContinuousOn (f + separableSum g) (effective_domain (f + separableSum g)))
    (hunique :
      ∀ xBar ∈ effective_domain (f + separableSum g), ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin (f + separableSum g) xBar i))
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {y | (f + separableSum g) y ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory (f + separableSum g) x)
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar atTop x) :
    ∀ n ≤ p,
      ∃ ψ : ℕ → ℕ,
        StrictMono ψ ∧
          Tendsto (fun m ↦ x (ψ m)) atTop (𝓝 xBar) ∧
            Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) n)
              atTop (𝓝 xBar) ∧
              ∀ j : Fin p, j.1 < n →
                xBar j ∈ alternating_minimization_argmin (f + separableSum g) xBar j := by
  intro n
  induction n with
  | zero =>
      intro _
      rcases MapClusterPt.tendsto_subseq hxBar with ⟨ψ, hψ, hiter⟩
      refine ⟨ψ, hψ, hiter, ?_, ?_⟩
      · simpa using! hiter
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
  | succ n ihn =>
      intro hn
      have hnLt : n < p := Nat.lt_of_succ_le hn
      let i : Fin p := ⟨n, hnLt⟩
      rcases ihn (Nat.le_of_lt hnLt) with ⟨ψ, hψ, hiter, hstage, hblocks⟩
      rcases AlternatingMinimization.PrefixState.stage_succ_has_convergent_refinement
          (f + separableSum g) x hclosed hlevel htraj (ψ := ψ) hnLt with
        ⟨φ, hφ, y, hnext⟩
      let ψ' : ℕ → ℕ := ψ ∘ φ
      have hψ' : StrictMono ψ' := hψ.comp hφ
      have hiter' : Tendsto (fun m ↦ x (ψ' m)) atTop (𝓝 xBar) := by
        simpa [ψ', Function.comp] using! hiter.comp hφ.tendsto_atTop
      have hstage' :
          Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ' m) i.1)
            atTop (𝓝 xBar) := by
        simpa [ψ', Function.comp, i] using! hstage.comp hφ.tendsto_atTop
      have hnext' :
          Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ' m) (i.1 + 1))
            atTop (𝓝 y) := by
        simpa [ψ', Function.comp] using hnext
      have hxBarDom : xBar ∈ effective_domain (f + separableSum g) :=
        AlternatingMinimization.ClusterPoint.mem_effective_domain_of_initial_sublevel
          (f + separableSum g) x hclosed htraj hxBar
      have hFiter : Tendsto (fun m ↦ (f + separableSum g) (x (ψ' m))) atTop (𝓝 ((f + separableSum g) xBar)) :=
        alternating_minimization_tendsto_objective_of_tendsto
          (f + separableSum g) hcont hxBarDom hiter' (fun m ↦
            alternating_minimization_iterate_mem_effective_domain (f + separableSum g) x htraj (ψ' m))
      have hFshift : Tendsto (fun m ↦ (f + separableSum g) (x (ψ' m + 1))) atTop (𝓝 ((f + separableSum g) xBar)) :=
        alternating_minimization_shifted_objective_tendsto (f + separableSum g) x htraj hψ' hFiter
      have hFstage :
          Tendsto (fun m ↦ (f + separableSum g) (alternating_minimization_prefix_state x (ψ' m) i.1))
            atTop (𝓝 ((f + separableSum g) xBar)) :=
        alternating_minimization_tendsto_objective_of_tendsto
          (f + separableSum g) hcont hxBarDom hstage' (fun m ↦
            (alternating_minimization_prefix_state_mem_effective_domain_and_le
              (f + separableSum g) x htraj (ψ' m)
              (alternating_minimization_iterate_mem_effective_domain (f + separableSum g) x htraj (ψ' m))
              i.1 (Nat.le_of_lt i.is_lt)).1)
      have hFnext :
          Tendsto (fun m ↦ (f + separableSum g) (alternating_minimization_prefix_state x (ψ' m) (i.1 + 1)))
            atTop (𝓝 ((f + separableSum g) xBar)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hFshift hFstage ?_ ?_
        · intro m
          exact alternating_minimization_next_iterate_objective_le_prefix_state
            (f + separableSum g) x htraj (ψ' m) (i.1 + 1)
        · intro m
          exact alternating_minimization_prefix_state_succ_objective_le
            (f + separableSum g) x htraj (ψ' m) i.1 i.is_lt
      have hyUpdate : Inseparable y (Function.update xBar i (y i)) :=
        alternating_minimization_prefix_state_limit_inseparable_update
          x ψ' i hstage' hnext'
      have hupdated :=
        alternating_minimization_limit_block_updated_value_eq_cluster_value
          (f + separableSum g) x hclosed hcont htraj xBar y i hxBarDom hyUpdate hnext' hFnext
      have hyArgmin : y i ∈ alternating_minimization_argmin (f + separableSum g) xBar i := by
        refine (mem_alternating_minimization_argmin_update_iff).2 ?_
        rw [isMinOn_iff]
        intro zi _
        by_cases hzi : zi ∈ effective_domain (g i)
        · have hzUpdate : Function.update xBar i zi ∈ effective_domain (f + separableSum g) :=
            hmodel.update_mem_effective_domain i hxBarDom hzi
          have hmovingUpdate :
              ∀ m,
                Function.update
                    (alternating_minimization_prefix_state x (ψ' m) i.1)
                    i zi ∈ effective_domain (f + separableSum g) := by
            intro m
            have hmDom :=
              (alternating_minimization_prefix_state_mem_effective_domain_and_le
                (f + separableSum g) x htraj (ψ' m)
                (alternating_minimization_iterate_mem_effective_domain (f + separableSum g) x htraj (ψ' m))
                i.1 (Nat.le_of_lt i.is_lt)).1
            exact hmodel.update_mem_effective_domain i hmDom hzi
          exact
            alternating_minimization_limit_block_compare_with_recovered_competitor
              (f + separableSum g) x hcont htraj xBar y i hstage' hFnext hupdated.2 hzUpdate
              tendsto_const_nhds hmovingUpdate
        · have hziTop : g i zi = ⊤ := by
            exact top_unique <| not_lt.mp (by simpa [effective_domain] using hzi)
          have hrestNeBot :
              (∑ j ∈ Finset.univ.erase i,
                  g j ((Function.update xBar i zi) j)) ≠ ⊥ :=
            EReal.finset_sum_ne_bot
              (Finset.univ.erase i)
              (fun j ↦ g j ((Function.update xBar i zi) j))
              (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
          have hsumTop : separableSum g (Function.update xBar i zi) = ⊤ := by
            rw [separableSum_apply]
            have hactiveTop : g i ((Function.update xBar i zi) i) = ⊤ := by
              simpa using hziTop
            calc
              ∑ j : Fin p, g j ((Function.update xBar i zi) j) =
                  g i ((Function.update xBar i zi) i) +
                    ∑ j ∈ Finset.univ.erase i,
                      g j ((Function.update xBar i zi) j) := by
                symm
                exact
                  Finset.add_sum_erase Finset.univ
                    (fun j : Fin p ↦ g j ((Function.update xBar i zi) j))
                    (Finset.mem_univ i)
              _ = ⊤ := by
                rw [hactiveTop, EReal.top_add_of_ne_bot hrestNeBot]
          have hcompetitorTop : (f + separableSum g) (Function.update xBar i zi) = ⊤ := by
            rw [Pi.add_apply, hsumTop]
            exact EReal.add_top_of_ne_bot (hmodel.f_ne_bot _)
          rw [hcompetitorTop]
          exact le_top
      have hyEq : y = xBar :=
        alternating_minimization_limit_block_eq_cluster_point
          (f + separableSum g) xBar y i hxBarDom hyUpdate hyArgmin hupdated.2 hunique
      refine ⟨ψ', hψ', hiter', ?_, ?_⟩
      · simpa [hyEq] using hnext'
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simpa [hyEq] using hyArgmin
        · have hjLt : j.1 < n := by
            have hjLe : j.1 ≤ n := Nat.lt_succ_iff.mp (by simpa [i] using hj)
            exact lt_of_le_of_ne hjLe (fun hEq ↦ hji (Fin.ext hEq))
          exact hblocks j hjLt

end AlternatingMinimization

variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]

variable (f : ((i : Fin p) → Ei i) → EReal)
variable (g : (i : Fin p) → Ei i → EReal)
variable (x : ℕ → (i : Fin p) → Ei i)

/-- Every cluster point of successive composite alternating-minimization steps from a feasible
initial iterate is a coordinatewise minimum of `f + separableSum g` if real sublevels are bounded
and each fixed-base block argmin at a feasible base is subsingleton. -/
theorem alternating_minimization_composite_cluster_point_coordinatewise_minimum
    (hunique :
      ∀ xBar ∈ effective_domain (f + separableSum g), ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin (f + separableSum g) xBar i))
    (hlevel :
      ∀ α : ℝ, Bornology.IsBounded {y | (f + separableSum g) y ≤ (α : EReal)})
    (hx0 : x 0 ∈ effective_domain (f + separableSum g))
    (hstep : ∀ k : ℕ, IsAlternatingMinimizationCompositeStep f g (x k) (x (k + 1)))
    (xBar : (i : Fin p) → Ei i)
    (hxBar : MapClusterPt xBar atTop x) :
    is_coordinatewise_minimum (f + separableSum g) xBar := by
  have htraj :
      is_alternating_minimization_trajectory (f + separableSum g) x :=
    is_alternating_minimization_trajectory_of_composite_steps
      (f := f)
      (g := g)
      hx0
      hstep
  have hmodel : IsAlternatingMinimizationCompositeModel f g :=
    (hstep 0).toIsAlternatingMinimizationCompositeModel
  rcases hmodel.objective_regular with
    ⟨hclosed, hcont⟩
  have hxBarDom : xBar ∈ effective_domain (f + separableSum g) :=
    AlternatingMinimization.ClusterPoint.mem_effective_domain_of_initial_sublevel
      (f + separableSum g) x hclosed htraj hxBar
  rcases AlternatingMinimization.alternating_minimization_composite_prefix_state_stage_induction
      f g x hmodel hclosed hcont hunique hlevel htraj hxBar
      p (le_rfl : p ≤ p) with
    ⟨ψ, hψ, hiter, hstage, hblocks⟩
  refine ⟨hxBarDom, ?_⟩
  intro i
  exact (mem_alternating_minimization_argmin_iff).1 (hblocks i i.is_lt)

end
