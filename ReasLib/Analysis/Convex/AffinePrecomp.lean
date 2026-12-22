/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.LinearImage
import Mathlib.Tactic.Ring

/-!
# Affine changes of variables for convex functions

On a finite real coordinate space, precomposition by a linear equivalence and
translation of the input preserve proper convexity of extended-real-valued functions.
Translation of the input also commutes with the convex function closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

/-- Precomposition by a linear equivalence preserves proper convexity on `Set.univ`. -/
lemma properConvexFunctionOn_precomp_linearEquiv {n : Nat}
    (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real)) {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => f (A x)) := by
  exact properConvexFunctionOn_precomp_linearMap_surjective A.toLinearMap A.surjective hf

/-- Translating the input preserves proper convexity on `Set.univ`. -/
lemma properConvexFunctionOn_translate {n : Nat} (a : Fin n → Real)
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => f (x - a)) := by
  classical
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin n → Real)), f (x - a) ≠ (⊥ : EReal) := by
    intro x hx
    exact hf.2.2 (x - a) (by simp)
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => f (x - a)) := by
    -- Use the segment inequality characterization and rewrite by translation.
    refine
      (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := fun x => f (x - a))
          (hC := convex_univ) (hnotbot := hnotbot)).2 ?_
    intro x hx y hy t ht0 ht1
    have hseg :=
      (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
          (hC := convex_univ) (hnotbot := hf.2.2)).1 hf.1 (x - a) (by simp) (y - a) (by simp) t
        ht0 ht1
    have hlin : ((1 - t) • x + t • y) - a = (1 - t) • (x - a) + t • (y - a) := by
      -- Affine combination commutes with translation.
      ext i
      simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg, smul_eq_mul, add_mul]
      ring
    simpa [hlin] using hseg
  have hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (fun x => f (x - a))) := by
    rcases hf.2.1 with ⟨⟨x, μ⟩, hp⟩
    refine ⟨(x + a, μ), mem_epigraph_univ_iff.mpr ?_⟩
    simpa using (mem_epigraph_univ_iff.mp hp)
  exact ⟨hconv, hne, hnotbot⟩


/-- Translating the argument of a function commutes with its extended-real convex closure. -/
lemma convexFunctionClosure_translate {n : ℕ} (a : Fin n → ℝ)
    (f : (Fin n → ℝ) → EReal) :
    convexFunctionClosure (fun x ↦ f (x + a)) =
      fun x ↦ convexFunctionClosure f (x + a) := by
  classical
  by_cases hf : ∀ x, f x ≠ (⊥ : EReal)
  · have ht : ∀ x, (fun y ↦ f (y + a)) x ≠ (⊥ : EReal) := fun x ↦ hf (x + a)
    simp only [convexFunctionClosure, dite_eq_left hf, dite_eq_left ht, lowerSemicontinuousHull_eq_envelope]
    have h := ERealFunction.lowerSemicontinuousHull_isGreatest f
    have hshift := ERealFunction.lowerSemicontinuousHull_isGreatest (fun x ↦ f (x + a))
    apply le_antisymm
    · have hb : (fun x ↦ ERealFunction.lowerSemicontinuousEnvelope
          (fun x ↦ f (x + a)) (x - a)) ≤ ERealFunction.lowerSemicontinuousEnvelope f :=
        h.2 ⟨hshift.1.1.comp (continuous_id.sub continuous_const), fun x ↦ by
          simpa using hshift.1.2 (x - a)⟩
      intro x
      simpa using hb (x + a)
    · exact hshift.2 ⟨h.1.1.comp (continuous_id.add continuous_const),
        fun x ↦ h.1.2 (x + a)⟩
  · push Not at hf
    obtain ⟨x, hx⟩ := hf
    have ht : ∃ y, f (y + a) = (⊥ : EReal) := ⟨x - a, by simpa using hx⟩
    rw [convexFunctionClosure_eq_bot_of_exists_bot ht,
      convexFunctionClosure_eq_bot_of_exists_bot ⟨x, hx⟩]
