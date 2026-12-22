/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.InfimalConvolution
import Mathlib.Data.EReal.BigOperators
import ReasLib.Data.EReal.IndependentSum
import ReasLib.Data.EReal.Infimum

/-!
# Conjugates of finite infimal convolutions

The coordinate Fenchel conjugate of a finite infimal convolution is the
pointwise sum of the conjugates when each summand avoids negative infinity.
Applying this identity to the conjugates of proper convex functions gives
the pointwise sum of their convex closures.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

open scoped Matrix

/-- The conjugate of a finite infimal convolution is the sum of the conjugates
whenever every summand avoids negative infinity. -/
theorem conjugate_infimalConvolutionFamily {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i x, f i x ≠ ⊥) :
    fenchelConjugate (infimalConvolutionFamily f) = fun p ↦ ∑ i, fenchelConjugate (f i) p := by
  funext p
  let cost := fun u : Fin m → Fin n → ℝ ↦ ∑ i, f i (u i)
  have split (u : Fin m → Fin n → ℝ) :
      ((dotProduct (∑ i, u i) p : ℝ) : EReal) - cost u =
        ∑ i, (((dotProduct (u i) p : ℝ) : EReal) - f i (u i)) := by
    rw [sum_dotProduct, EReal.coe_finsetSum, sub_eq_add_neg, EReal.neg_finset_sum _ _ (fun i _ ↦ hf i (u i))]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib]
  simp only [fenchelConjugate_eq_iSup]
  rw [← EReal.iSup_fin_sum]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun u ↦ ?_)
  · let F := {u : Fin m → Fin n → ℝ // ∑ i, u i = x}
    have hval : infimalConvolutionFamily f x = ⨅ u : F, cost u := by
      rw [← sInf_range]
      unfold infimalConvolutionFamily
      congr 1
      ext t
      exact ⟨fun ⟨u, hu, ht⟩ ↦ ⟨⟨u, hu⟩, ht.symm⟩, fun ⟨u, ht⟩ ↦ ⟨u.val, u.property, ht.symm⟩⟩
    rw [hval, erealReal_sub_iInf_eq_iSup_sub]
    apply iSup_le
    intro u
    exact le_iSup_of_le u.val (by simpa only [u.property] using (split u.val).le)
  · rw [← split]
    apply le_iSup_of_le (∑ i, u i)
    exact EReal.sub_le_sub le_rfl (sInf_le ⟨u, rfl, rfl⟩ : infimalConvolutionFamily f _ ≤ cost u)

/-- Conjugating the convolution of conjugates gives the sum of convex closures. -/
theorem conjugate_infimalConvolutionFamily_conjugates {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    fenchelConjugate (infimalConvolutionFamily fun i ↦ fenchelConjugate (f i)) =
      fun p ↦ ∑ i, convexFunctionClosure (f i) p := by
  rw [conjugate_infimalConvolutionFamily _ (fun i x ↦ (proper_fenchelConjugate_of_proper n (hf i)).2.2 x trivial)]
  funext p
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (biconjugate_eq_convexFunctionClosure (hf i).1) p

end ERealConvex
