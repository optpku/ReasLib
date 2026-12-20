/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function.Pointwise
public import ReasLib.Analysis.Convex.RecessionFunction
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Analysis.Convex.RecessionFunction.Calculus
import ReasLib.Analysis.Convex.RecessionCone.Calculus
import ReasLib.Data.EReal.FiniteSum

/-!
# Recession functions and pointwise operations

For closed proper convex functions on real coordinate spaces, taking the
recession function commutes with finite pointwise sums and pointwise
suprema when the resulting function is finite somewhere. It also
commutes with precomposition by a linear map whose range meets the
effective domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 9 (linear precomposition).
-/

public section

noncomputable section

open Filter
open scoped BigOperators Pointwise Topology

private theorem coe_recession_eq_recessionFunctionEReal {n : Nat}
    (f : (Fin n → ℝ) → Set.Ioi (⊥ : EReal))
    (hdom : (ERealFunction.effectiveDomain f).Nonempty) :
    (fun y => (ERealFunction.recession f hdom y : EReal)) =
      recessionFunctionEReal (fun x => (f x : EReal)) := by
  funext y
  have h := ERealFunction.recession_apply f
    (show (effective_domain (fun x ↦ (f x : EReal))).Nonempty from hdom) y
  refine h.trans ?_
  rw [recessionFunctionEReal]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private theorem scaledRay_tendsto {n : Nat} {f : (Fin n → ℝ) → EReal}
    (hproper : ProperConvexFunctionOn Set.univ f)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    {x : Fin n → ℝ} (hx : x ∈ effective_domain f) (y : Fin n → ℝ) :
    Tendsto (fun α : Set.Ioi (0 : ℝ) => f (x + (α : ℝ) • y) / (α : ℝ))
      atTop (𝓝 (recessionFunctionEReal f y)) ∧ recessionFunctionEReal f y ≠ ⊥ := by
  let F : (Fin n → ℝ) → Set.Ioi (⊥ : EReal) :=
    fun z => ⟨f z, properConvexFunctionOn_univ_imp_bot_lt hproper z⟩
  have hF : F ∈ ERealFunction.gammaZero (Fin n → ℝ) := by
    refine ERealFunction.mem_gammaZero_iff.mpr ⟨hclosed.2, ⟨⟨x, hx⟩, Set.Subset.rfl, ?_⟩⟩
    intro a ha b hb t ht ht'
    exact (ERealFunction.convex_epigraph_iff_jensen_on_dom f).mp
      ((convexFunctionOn_univ_iff_is_convex_function f).mp hproper.1) ha hb ht ht'
  have hrec := congrFun (coe_recession_eq_recessionFunctionEReal F hF.2.nonempty) y
  change (ERealFunction.recession F hF.2.nonempty y : EReal) = recessionFunctionEReal f y
    at hrec
  rw [← hrec]
  exact ⟨ERealFunction.tendsto_scaled_ray_values_to_recessionFunction F hF hx y,
    ne_of_gt (ERealFunction.recession F hF.2.nonempty y).2⟩

/-- Recession commutes with linear precomposition of a closed proper convex coordinate
function when the range of the map contains a point where the function is finite. -/
theorem recessionFunctionEReal_comp_linearMap {n m : Nat} {g : (Fin m → ℝ) → EReal}
    (hproper : ProperConvexFunctionOn Set.univ g)
    (hclosed : ERealFunction.ClosedConvexFunction g)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfinite : ∃ x, g (A x) ≠ (⊤ : EReal)) :
    recessionFunctionEReal (fun x => g (A x)) =
      fun y => recessionFunctionEReal g (A y) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := ⟨A, A.continuous_of_finiteDimensional⟩
  let F : (Fin m → ℝ) → Set.Ioi (⊥ : EReal) :=
    fun z => ⟨g z, properConvexFunctionOn_univ_imp_bot_lt hproper z⟩
  obtain ⟨x, hx⟩ := hfinite
  have hxdom : A x ∈ ERealFunction.effectiveDomain F :=
    ERealFunction.mem_effectiveDomain_iff.mpr (lt_top_iff_ne_top.mpr hx)
  have hF : F ∈ ERealFunction.gammaZero (Fin m → ℝ) := by
    refine ERealFunction.mem_gammaZero_iff.mpr ⟨hclosed.2, ⟨⟨A x, hxdom⟩, Set.Subset.rfl, ?_⟩⟩
    intro a ha b hb t ht ht'
    exact (ERealFunction.convex_epigraph_iff_jensen_on_dom g).mp
      ((convexFunctionOn_univ_iff_is_convex_function g).mp hproper.1) ha hb ht ht'
  have hdom : (Set.range L ∩ ERealFunction.effectiveDomain F).Nonempty :=
    ⟨A x, ⟨x, rfl⟩, hxdom⟩
  have hcomp := ERealFunction.effectiveDomain_comp_nonempty_of_range_inter_nonempty F L hdom
  calc
    recessionFunctionEReal (fun x => g (A x)) =
        (fun y => (ERealFunction.recession (F ∘ L) hcomp y : EReal)) :=
      (coe_recession_eq_recessionFunctionEReal (F ∘ L) hcomp).symm
    _ = (fun y => (ERealFunction.recession F hF.2.nonempty (L y) : EReal)) :=
      ERealFunction.recessionFunction_comp_continuousLinearMap F hF L hdom
    _ = fun y => recessionFunctionEReal g (A y) := by
      funext y
      exact congrFun (coe_recession_eq_recessionFunctionEReal F hF.2.nonempty) (L y)

/-- The recession function of a finite sum of closed proper convex functions is the sum of
their recession functions, provided the sum is finite at some point. -/
theorem recessionFunctionEReal_finSum {n m : Nat} {f : Fin m → (Fin n → ℝ) → EReal}
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hfinite : ∃ x, (∑ i, f i x) ≠ (⊤ : EReal)) :
    recessionFunctionEReal (fun x => ∑ i, f i x) =
      fun y => ∑ i, recessionFunctionEReal (f i) y := by
  classical
  have hp := properConvexFunctionOn_sum_of_exists_ne_top hproper hfinite
  have hc := closedConvexFunction_sum_of_closed hclosed hproper
  obtain ⟨x, hx⟩ := hfinite
  have hxSum : x ∈ effective_domain (fun x => ∑ i, f i x) := lt_top_iff_ne_top.mpr hx
  have hxAll : ∀ i, x ∈ effective_domain (f i) := by
    rw [effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot f
      (fun i z => (hproper i).2.2 z (by simp))] at hxSum
    exact Set.mem_iInter.mp hxSum
  funext y
  have hterms := fun i => scaledRay_tendsto (hproper i) (hclosed i) (hxAll i) y
  have hsum (s : Finset (Fin m)) :
      Tendsto
        (fun α : Set.Ioi (0 : ℝ) => ∑ i ∈ s, f i (x + (α : ℝ) • y) / (α : ℝ))
        atTop (𝓝 (∑ i ∈ s, recessionFunctionEReal (f i) y)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      have hbot := EReal.finset_sum_ne_bot s (fun j => recessionFunctionEReal (f j) y)
        (fun j _ => (hterms j).2)
      have hadd : ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
          (recessionFunctionEReal (f i) y, ∑ j ∈ s, recessionFunctionEReal (f j) y) :=
        EReal.continuousAt_add (.inr hbot) (.inl (hterms i).2)
      simpa only [Finset.sum_insert hi, Function.comp_def] using
        hadd.tendsto.comp ((hterms i).1.prodMk_nhds hs)
  have hscale (α : Set.Ioi (0 : ℝ)) (s : Finset (Fin m)) :
      (∑ i ∈ s, f i (x + (α : ℝ) • y)) / (α : ℝ) =
        ∑ i ∈ s, f i (x + (α : ℝ) • y) / (α : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      simp only [Finset.sum_insert hi]
      rw [EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr α.2.le), hs]
  have hleft := (scaledRay_tendsto hp hc hxSum y).1
  simp only [hscale] at hleft
  exact tendsto_nhds_unique hleft (hsum Finset.univ)

private theorem realEpigraph_recessionFunctionEReal_eq_rayRecessionCone {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hproper : ProperConvexFunctionOn Set.univ f) :
    realEpigraph (recessionFunctionEReal f) = Set.rayRecessionCone ℝ (realEpigraph f) := by
  let F : (Fin n → ℝ) → Set.Ioi (⊥ : EReal) :=
    fun x => ⟨f x, properConvexFunctionOn_univ_imp_bot_lt hproper x⟩
  have hdom : (ERealFunction.effectiveDomain F).Nonempty := by
    obtain ⟨x, hx⟩ := properConvexFunctionOn_effectiveDomain_nonempty hproper
    rw [effectiveDomain_eq] at hx
    exact ⟨x, hx.2⟩
  have h := ERealFunction.realEpigraph_recession_eq_translationRecessionCone F hdom
  rw [coe_recession_eq_recessionFunctionEReal F hdom] at h
  change realEpigraph (recessionFunctionEReal f) =
    Set.translationRecessionCone (realEpigraph f) at h
  rw [h]
  ext y
  rw [Set.mem_translationRecessionCone_iff]
  constructor
  · intro hy
    apply mem_recessionCone_of_add_mem ((convexFunctionOn_univ_iff_is_convex_function f).mp hproper.1)
    intro x hx
    apply hy
    exact Set.mem_add.mpr ⟨y, by simp, x, hx, add_comm y x⟩
  · intro hy z hz
    rcases Set.mem_add.mp hz with ⟨a, ha, x, hx, rfl⟩
    have ha' : a = y := Set.mem_singleton_iff.mp ha
    subst a
    simpa only [one_smul, add_comm] using
      (Set.mem_rayRecessionCone_iff.mp hy hx 1 zero_le_one)

/-- The recession function of a pointwise supremum of closed proper convex functions is the
supremum of their recession functions if the supremum is finite at some point. -/
theorem recessionFunctionEReal_iSup {n : Nat} {I : Type*} {f : I → (Fin n → ℝ) → EReal}
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hfinite : ∃ x, (⨆ i, f i x) ≠ (⊤ : EReal) ∧ (⨆ i, f i x) ≠ (⊥ : EReal)) :
    recessionFunctionEReal (fun x => ⨆ i, f i x) =
      fun y => ⨆ i, recessionFunctionEReal (f i) y := by
  have hp := properConvexFunctionOn_iSup_of_exists hproper hfinite
  have hfamily : realEpigraph (fun x => ⨆ i, f i x) = ⋂ i, realEpigraph (f i) :=
    realEpigraph_iSup_eq_iInter
  have hrec : realEpigraph (fun y => ⨆ i, recessionFunctionEReal (f i) y) =
      ⋂ i, realEpigraph (recessionFunctionEReal (f i)) :=
    realEpigraph_iSup_eq_iInter
  have hne : (⋂ i, realEpigraph (f i)).Nonempty := by
    rw [← hfamily, ← epigraph_univ_eq_realEpigraph]
    exact hp.2.1
  have hepi :
      realEpigraph (recessionFunctionEReal (fun x => ⨆ i, f i x)) =
        realEpigraph (fun y => ⨆ i, recessionFunctionEReal (f i) y) := by
    rw [realEpigraph_recessionFunctionEReal_eq_rayRecessionCone hp, hfamily, hrec,
      recessionCone_iInter_eq_iInter (fun i => realEpigraph (f i))
        (fun i => (hclosed i).2.isClosed_real_epigraph)
        (fun i => (convexFunctionOn_univ_iff_is_convex_function (f i)).mp (hproper i).1) hne]
    exact Set.iInter_congr (fun i =>
      (realEpigraph_recessionFunctionEReal_eq_rayRecessionCone (hproper i)).symm)
  exact le_antisymm (realEpigraph_subset_realEpigraph_iff.mp hepi.symm.subset)
    (realEpigraph_subset_realEpigraph_iff.mp hepi.subset)
