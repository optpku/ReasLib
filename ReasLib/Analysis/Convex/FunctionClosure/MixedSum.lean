/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure.Segment
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Tactic.FinCases

/-!
# Closure of sums under mixed domain conditions

Convex-function closure commutes with a finite sum of proper convex
functions if they share a domain point that lies in the relative interior
of the domain of each summand that is not closed. For closed summands the
common point may lie on the boundary. For two proper convex functions,
the sum is proper when the domain of the first meets the relative
interior of the domain of the second.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

open scoped Topology BigOperators
open Filter

/-- Closure commutes with a finite sum of proper convex functions if they have a
common domain point that lies in the relative interior for every summand that is
not closed. Closed summands may meet the point on their domain boundary. -/
theorem convexFunctionClosure_sum_of_mixed_domain {n m : ℕ}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, x.ofLp ∈ effectiveDomain Set.univ (f i))
    (hqual : ∀ i, ERealFunction.ClosedConvexFunction (f i) ∨
      x ∈ euclideanRelativeInterior n (WithLp.ofLp ⁻¹' effectiveDomain Set.univ (f i))) :
    convexFunctionClosure (fun z ↦ ∑ i, f i z) = fun z ↦ ∑ i, convexFunctionClosure (f i) z := by
  let g (i : Fin m) := convexFunctionClosure (f i)
  have hg i := (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (hf i)).1
  have hbot i z : g i z ≠ ⊥ := (hg i).2.2.2 z (Set.mem_univ z)
  have hclosed := closedConvexFunction_sum_of_closed (fun i ↦ (hg i).1) (fun i ↦ (hg i).2)
  have hfix := convexFunctionClosure_eq_of_closedConvexFunction hclosed
    (fun z ↦ EReal.finset_sum_ne_bot _ _ (fun i _ ↦ hbot i z))
  have hproper := properConvexFunctionOn_sum_of_exists_ne_top hf
    ⟨x.ofLp, EReal.finset_sum_ne_top _ _ (fun i _ ↦ mem_effectiveDomain_imp_ne_top (hx i))⟩
  apply le_antisymm _ _
  · intro y
    let Y := WithLp.toLp 2 y
    let path (t : ℝ) := (1 - t) • x.ofLp + t • y
    have hi (i) : Tendsto (fun t ↦ f i (path t)) (𝓝[<] (1 : ℝ)) (𝓝 (g i y)) := by
      rcases hqual i with hc | hr
      · have he := convexFunctionClosure_eq_of_closedConvexFunction hc
          (fun z ↦ (hf i).2.2 z (Set.mem_univ z))
        simpa only [g, he] using closedProperConvexFunction_eq_limit_along_segment hc (hf i) (hx i) Y
      · exact (convexFunctionClosure_eq_limit_along_segment hr).1 (hf i) Y
    have hs (s : Finset (Fin m)) :
        Tendsto (fun t ↦ ∑ i ∈ s, f i (path t)) (𝓝[<] (1 : ℝ)) (𝓝 (∑ i ∈ s, g i y)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih =>
        simp only [Finset.sum_insert h]
        exact (EReal.continuousAt_add (Or.inr (EReal.finset_sum_ne_bot s _ (fun j _ ↦ hbot j y)))
          (Or.inl (hbot i y))).tendsto.comp ((hi i).prodMk_nhds ih)
    have hc := (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri hproper).1.1
    have hp : Continuous path := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    have hl := ((hc.2.comp hp).lowerSemicontinuousWithinAt (Set.Iio 1) 1).le_liminf
    have hle := Filter.liminf_le_liminf (f := 𝓝[<] (1 : ℝ))
      (Eventually.of_forall fun t ↦ convexFunctionClosure_le_self (f := fun z ↦ ∑ i, f i z) (path t))
    simpa [path] using (hl.trans hle).trans (hs Finset.univ).liminf_eq.le
  · rw [← hfix]
    exact convexFunctionClosure_mono fun z ↦
      Finset.sum_le_sum fun i _ ↦ convexFunctionClosure_le_self (f := f i) z

/-- A mixed domain/relative-interior qualification provides a point where the sum
is below positive infinity, even without convexity or properness. -/
theorem nonempty_effectiveDomain_add_of_dom_inter_ri {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (h : (WithLp.ofLp ⁻¹' effectiveDomain Set.univ p ∩
      euclideanRelativeInterior n (WithLp.ofLp ⁻¹' effectiveDomain Set.univ q)).Nonempty) :
    (effectiveDomain Set.univ (fun x ↦ p x + q x)).Nonempty := by
  obtain ⟨x, hp, hr⟩ := h
  have hq : x.ofLp ∈ effectiveDomain Set.univ q :=
    (euclideanRelativeInterior_subset_closure n _).1 hr
  refine ⟨x.ofLp, ?_⟩
  rw [effectiveDomain_eq]
  exact ⟨Set.mem_univ _, lt_top_iff_ne_top.mpr
    (EReal.add_ne_top (mem_effectiveDomain_imp_ne_top hp) (mem_effectiveDomain_imp_ne_top hq))⟩

namespace ERealConvex

/-- The sum of two proper convex functions is proper when the left effective
domain meets the relative interior of the right effective domain. -/
theorem proper_add_of_dom_inter_ri
    {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hproperP : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) p)
    (hproperQ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) q)
    (hnonemptyDomInterRi :
      Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) p)
          ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) q))) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun x => p x + q x) := by
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i => Fin.cases p (fun _ => q) i
  have hproperTwo :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · exact hproperP
    · exact hproperQ
  have hsumDomNonempty :
      Set.Nonempty
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun x => p x + q x)) :=
    nonempty_effectiveDomain_add_of_dom_inter_ri p q hnonemptyDomInterRi
  have hsumExists : ∃ x : Fin n → ℝ, (∑ i : Fin 2, fTwo i x) ≠ (⊤ : EReal) := by
    rcases hsumDomNonempty with ⟨x0, hx0DomSum⟩
    refine ⟨x0, ?_⟩
    have hx0NotTop :
        (fun x => p x + q x) x0 ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ)))
        (f := fun x => p x + q x) (x := x0) hx0DomSum
    simpa only [fTwo, Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1),
      Fin.cases_zero, Fin.cases_succ] using hx0NotTop
  have hproperSumTwo :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x => ∑ i : Fin 2, fTwo i x) :=
    properConvexFunctionOn_sum_of_exists_ne_top (f := fTwo) hproperTwo hsumExists
  simpa only [fTwo, Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1),
    Fin.cases_zero, Fin.cases_succ] using hproperSumTwo

end ERealConvex
