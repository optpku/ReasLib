/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Data.EReal.FiniteSum

/-!
# Pointwise sums and suprema of convex functions

For extended-real-valued convex functions on real coordinate spaces, finite
sums of closed proper functions and pointwise suprema of closed functions
are closed. A finite sum of proper convex functions is proper if the
summands share a point in their effective domains. The supremum of a family
of proper convex functions is proper when that supremum is finite somewhere.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 9 and 20.
-/

public section

noncomputable section

open scoped BigOperators Topology

/-- A finite sum of closed proper convex functions is closed. -/
lemma closedConvexFunction_sum_of_closed
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hclosed : ∀ i : Fin m, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    ERealFunction.ClosedConvexFunction (fun x => Finset.univ.sum (fun i => f i x)) := by
  classical
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => Finset.univ.sum (fun i => f i x)) := by
    have hconv :=
      convexFunctionOn_linearCombination_of_proper (f := f) (lam := fun _ => (1 : Real))
        (hlam := by intro i; exact zero_le_one) (hf := hproper)
    simpa [one_mul] using hconv
  have hconv : ConvexFunction (fun x => Finset.univ.sum (fun i => f i x)) := by
    simpa [ConvexFunction] using hconv_on
  exact ⟨hconv, lowerSemicontinuous_finset_sum_ereal Finset.univ f
    (fun i _ => (hclosed i).2)⟩

/-- A finite sum of proper convex functions is proper if it is finite somewhere. -/
lemma properConvexFunctionOn_sum_of_exists_ne_top
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hexists : ∃ x : Fin n → Real, Finset.univ.sum (fun i => f i x) ≠ (⊤ : EReal)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x => Finset.univ.sum (fun i => f i x)) := by
  classical
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => Finset.univ.sum (fun i => f i x)) := by
    have hconv :=
      convexFunctionOn_linearCombination_of_proper (f := f) (lam := fun _ => (1 : Real))
        (hlam := by intro i; exact zero_le_one) (hf := hproper)
    simpa [one_mul] using hconv
  have hnotbot_sum :
      ∀ x : Fin n → Real, Finset.univ.sum (fun i => f i x) ≠ (⊥ : EReal) := by
    intro x
    exact EReal.finset_sum_ne_bot Finset.univ (fun i => f i x)
      (fun i _ => (hproper i).2.2 x (by simp))
  have hne_dom :
      Set.Nonempty
        (effectiveDomain (Set.univ : Set (Fin n → Real))
          (fun x => Finset.univ.sum (fun i => f i x))) := by
    rcases hexists with ⟨x, hx⟩
    have hx_sum :
        Finset.univ.sum (fun i => f i x) < (⊤ : EReal) := (lt_top_iff_ne_top).2 hx
    refine ⟨x, ?_⟩
    have hx_dom :
        x ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧
          Finset.univ.sum (fun i => f i x) < (⊤ : EReal)} :=
      ⟨by simp, hx_sum⟩
    simpa [effectiveDomain_eq] using hx_dom
  refine
    (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
      (S := (Set.univ : Set (Fin n → Real)))
      (f := fun x => Finset.univ.sum (fun i => f i x))).2 ?_
  refine ⟨hconv_on, hne_dom, ?_⟩
  intro x hx
  have hbot : Finset.univ.sum (fun i => f i x) ≠ (⊥ : EReal) := hnotbot_sum x
  have htop :
      Finset.univ.sum (fun i => f i x) ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → Real)))
      (f := fun x => Finset.univ.sum (fun i => f i x)) (x := x) hx
  exact ⟨hbot, htop⟩

/-- The pointwise supremum of closed convex functions is closed. -/
lemma closedConvexFunction_iSup_of_closed
    {n : Nat} {I : Type _} {f : I → (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i)) :
    ERealFunction.ClosedConvexFunction (fun x => iSup (fun i => f i x)) := by
  classical
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (fun x => iSup (fun i => f i x)) := by
    refine convexFunctionOn_iSup (f := f) ?_
    intro i
    simpa [ConvexFunction] using (hclosed i).1
  have hconv : ConvexFunction (fun x => iSup (fun i => f i x)) := by
    simpa [ConvexFunction] using hconv_on
  have hls :
      LowerSemicontinuous (fun x => iSup (fun i => f i x)) := by
    refine lowerSemicontinuous_iSup ?_
    intro i
    exact (hclosed i).2
  exact ⟨hconv, hls⟩

/-- A pointwise supremum of proper convex functions is proper if it is finite somewhere. -/
lemma properConvexFunctionOn_iSup_of_exists
    {n : Nat} {I : Type _} {f : I → (Fin n → Real) → EReal}
    (hproper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let fSup : (Fin n → Real) → EReal := fun x => iSup (fun i => f i x)
    (∃ x : Fin n → Real, fSup x ≠ (⊤ : EReal) ∧ fSup x ≠ (⊥ : EReal)) →
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fSup := by
  classical
  intro fSup hexists
  rcases hexists with ⟨x0, hx0_top, hx0_bot⟩
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fSup := by
    simpa [fSup] using
      (convexFunctionOn_iSup (f := f) (hf := fun i => (hproper i).1))
  have hI : Nonempty I := by
    by_contra hI
    have hI' : IsEmpty I := not_nonempty_iff.mp hI
    apply hx0_bot
    apply le_antisymm _ bot_le
    exact iSup_le (fun i => (hI'.false i).elim)
  obtain ⟨i0⟩ := hI
  have hnotbot : ∀ x : Fin n → Real, fSup x ≠ (⊥ : EReal) := by
    intro x hbot
    have hle : f i0 x ≤ fSup x := le_iSup (fun i => f i x) i0
    have hle' : f i0 x ≤ (⊥ : EReal) := by
      simpa [hbot] using hle
    have hbot_i0 : f i0 x = (⊥ : EReal) := le_antisymm hle' bot_le
    exact (hproper i0).2.2 x (by simp) hbot_i0
  have hne_dom :
      Set.Nonempty
        (effectiveDomain (Set.univ : Set (Fin n → Real)) fSup) := by
    have hxlt : fSup x0 < (⊤ : EReal) := (lt_top_iff_ne_top).2 hx0_top
    refine ⟨x0, ?_⟩
    have hx_dom :
        x0 ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ fSup x < (⊤ : EReal)} :=
      ⟨by simp, hxlt⟩
    simpa [effectiveDomain_eq] using hx_dom
  refine
    (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
      (S := (Set.univ : Set (Fin n → Real))) (f := fSup)).2 ?_
  refine ⟨hconv_on, hne_dom, ?_⟩
  intro x hx
  have hbot : fSup x ≠ (⊥ : EReal) := hnotbot x
  have htop :
      fSup x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → Real))) (f := fSup) (x := x) hx
  exact ⟨hbot, htop⟩

/-- The pointwise sum of finitely many proper convex functions is proper
when their effective domains share a point. -/
theorem properConvexFunctionOn_sum_of_common_domain
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hdom : (⋂ i : Fin m, effectiveDomain Set.univ (f i)).Nonempty) :
    ProperConvexFunctionOn Set.univ (fun x => ∑ i, f i x) := by
  obtain ⟨x, hx⟩ := hdom
  exact properConvexFunctionOn_sum_of_exists_ne_top hproper
    ⟨x, EReal.finset_sum_ne_top _ _ fun i _ =>
      mem_effectiveDomain_imp_ne_top (Set.mem_iInter.mp hx i)⟩
