/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Distance
public import ReasLib.Analysis.Convex.Conjugate.Norm
public import ReasLib.Analysis.Convex.Conjugate.Indicator
public import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.Analysis.Convex.Conjugate.InfimalConvolution
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.AffineMinorant.Proper
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Fenchel conjugates of sup-norm distances

The conjugate of the sup-norm distance to a nonempty convex set equals the
set's support function on the closed ℓ¹ unit ball and is positive infinity
outside. For a subspace it becomes the indicator of the intersection of that
ball with the orthogonal complement. The support function of this intersection
gives the best sup-norm approximation error by vectors in the span of a finite
family.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped Matrix BigOperators

namespace ERealConvex

/-- For a nonempty convex set, the conjugate of its sup-norm distance is the sum
of its coordinate support function and the indicator of the dual unit ball. -/
theorem fenchelConjugate_infDist_eq_indicator_add_support {n : ℕ}
    (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (hCne : C.Nonempty) :
    fenchelConjugate (fun x => (Metric.infDist x C : EReal)) =
      fun p => (if l1Norm p ≤ 1 then (0 : EReal) else ⊤) + SupportFunction.coordinate C p := by
  let f : (Fin n → ℝ) → EReal := fun x => (‖x‖ : EReal)
  have hdist : infimal_convolution f (extendedIndicator C) =
      fun x => (Metric.infDist x C : EReal) :=
    funext (infimal_convolution_norm_extendedIndicator_eq_infDist hCne)
  have hg := (properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hC hCne).2.2
  have hsplit := conjugate_function_infimal_convolution_eq_add f (extendedIndicator C)
    (fun x => EReal.coe_ne_bot ‖x‖) (fun x => hg x (Set.mem_univ x))
  have hsum : fenchelConjugate (infimal_convolution f (extendedIndicator C)) =
      fun p => fenchelConjugate f p + fenchelConjugate (extendedIndicator C) p := by
    funext p
    simp only [fenchelConjugate_eq_conjugate_function, hsplit, Pi.add_apply]
  rw [← hdist, hsum, fenchelConjugate_extendedIndicator_eq_coordinate]
  change (fun p => fenchelConjugate (fun x : Fin n → ℝ => (‖x‖ : EReal)) p +
    SupportFunction.coordinate C p) = _
  rw [fenchelConjugate_supNorm_eq_if_l1Norm_le_one]

/-- The conjugate of the sup-norm distance to a nonempty convex set equals its
coordinate support on the closed ℓ¹ unit ball and is positive infinity outside. -/
theorem fenchelConjugate_infDist {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C)
    (hCne : C.Nonempty) :
    fenchelConjugate (fun x : Fin n → ℝ => ((Metric.infDist x C : ℝ) : EReal)) =
      fun xStar : Fin n → ℝ =>
        if l1Norm xStar ≤ (1 : ℝ) then SupportFunction.coordinate C xStar else (⊤ : EReal) := by
  classical
  have hsum :=
    fenchelConjugate_infDist_eq_indicator_add_support (C := C) hC hCne
  funext xStar
  by_cases hxs : l1Norm xStar ≤ (1 : ℝ)
  · simp [hsum, hxs]
  · have hne_bot : SupportFunction.coordinate C xStar ≠ (⊥ : EReal) :=
      SupportFunction.coordinate_ne_bot_of_nonempty hCne xStar
    simp [hsum, hxs, hne_bot]

/-- The conjugate of the sup-norm distance to a submodule is the extended indicator
of the intersection of its orthogonal complement with the closed ℓ¹ unit ball. -/
theorem fenchelConjugate_infDist_submodule {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    fenchelConjugate (fun x => (Metric.infDist x (L : Set (Fin n → ℝ)) : EReal)) =
      extendedIndicator
        ({p : Fin n → ℝ | l1Norm p ≤ 1} ∩ (orthogonalComplement n L : Set (Fin n → ℝ))) := by
  have hsupport : SupportFunction.coordinate (L : Set (Fin n → ℝ)) =
      extendedIndicator (orthogonalComplement n L : Set (Fin n → ℝ)) := by
    rw [← fenchelConjugate_extendedIndicator_eq_coordinate,
      fenchelConjugate_extendedIndicator_submodule]
    congr 1
    ext p
    change (∀ x ∈ L, x ⬝ᵥ p = 0) ↔ ∀ x ∈ L, p ⬝ᵥ x = 0
    simp only [dotProduct_comm p]
  rw [fenchelConjugate_infDist _ L.convex ⟨0, L.zero_mem⟩, hsupport]
  funext p
  by_cases hp : l1Norm p ≤ 1
  · by_cases ho : p ∈ orthogonalComplement n L
    · have hp' : p ∈ {q : Fin n → ℝ | l1Norm q ≤ 1} ∩
          (orthogonalComplement n L : Set (Fin n → ℝ)) := ⟨hp, ho⟩
      rw [ite_eq_left hp, extendedIndicator_of_mem ho, extendedIndicator_of_mem hp']
    · have hp' : p ∉ {q : Fin n → ℝ | l1Norm q ≤ 1} ∩
          (orthogonalComplement n L : Set (Fin n → ℝ)) := fun h => ho h.2
      rw [ite_eq_left hp, extendedIndicator_of_not_mem ho, extendedIndicator_of_not_mem hp']
  · have hp' : p ∉ {q : Fin n → ℝ | l1Norm q ≤ 1} ∩
        (orthogonalComplement n L : Set (Fin n → ℝ)) := fun h => hp h.1
    rw [ite_eq_right hp, extendedIndicator_of_not_mem hp']

end ERealConvex

/-- Pairings with a fixed coordinate vector are bounded above over the intersection
of any set with the closed ℓ¹ unit ball. -/
theorem SupportFunction.bddAbove_dotProduct_l1UnitBall_inter {n : ℕ}
    (C : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    BddAbove ((fun y : Fin n → ℝ => dotProduct y x) ''
      ({y : Fin n → ℝ | l1Norm y ≤ 1} ∩ C)) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyD : l1Norm y ≤ 1 := hy.1
  have hdot : dotProduct y x ≤ ‖x‖ * l1Norm y := by
    rw [dotProduct_comm y x]
    simpa only [dotProduct, l1Norm_eq_sum_abs] using
      CoordinatePairing.dot_le_norm_mul_sum_abs x y
  exact hdot.trans (by simpa using mul_le_mul_of_nonneg_left hyD (norm_nonneg x))

namespace ERealConvex

/-- The best sup-norm approximation error by linear combinations of a finite
family is the real support function of the closed ℓ¹ unit ball intersected with
the orthogonal complement of the span. -/
theorem infNorm_sub_lincomb_eq_supportFunction {n m : Nat} (a : Fin m → Fin n → ℝ) :
    let L := Submodule.span ℝ (Set.range a)
    let D : Set (Fin n → ℝ) := {p | (∑ j, |p j|) ≤ 1}
    (fun x => sInf (Set.range fun ξ : Fin m → ℝ => ‖x - ∑ t, (ξ t) • a t‖)) =
      supportFunction (D ∩ (orthogonalComplement n L : Set (Fin n → ℝ))) := by
  let L := Submodule.span ℝ (Set.range a)
  let A := Fintype.linearCombination ℝ a
  let S : Set (Fin n → ℝ) :=
    {p : Fin n → ℝ | l1Norm p ≤ 1} ∩ (orthogonalComplement n L : Set (Fin n → ℝ))
  have hrange : Set.range A = (L : Set (Fin n → ℝ)) :=
    congrArg (fun M : Submodule ℝ (Fin n → ℝ) => (M : Set (Fin n → ℝ)))
      (Fintype.range_linearCombination ℝ a)
  have hsurj :
      Function.Surjective (fun ξ : Fin m → ℝ => (⟨A ξ, ⟨ξ, rfl⟩⟩ : Set.range A)) := by
    rintro ⟨y, ξ, rfl⟩
    exact ⟨ξ, rfl⟩
  have hdist (x : Fin n → ℝ) :
      sInf (Set.range fun ξ : Fin m → ℝ => ‖x - ∑ t, (ξ t) • a t‖) =
        Metric.infDist x (L : Set (Fin n → ℝ)) := by
    rw [← hrange, Metric.infDist_eq_iInf, sInf_range]
    simpa only [dist_eq_norm, A, Fintype.linearCombination_apply] using
      (Function.Surjective.iInf_comp hsurj (fun y : Set.range A => ‖x - y‖))
  let f : (Fin n → ℝ) → EReal := fun x => (Metric.infDist x (L : Set (Fin n → ℝ)) : EReal)
  have hstar : fenchelConjugate f = extendedIndicator S := fenchelConjugate_infDist_submodule L
  have hclosed := ERealFunction.closedProperConvex_coe_infDist (L : Set (Fin n → ℝ)) L.convex
  have hbiconj : fenchelConjugate (extendedIndicator S) = f := by
    rw [← hstar, fenchelConjugate_biconjugate_eq_clConv,
      clConv_eq_of_closedProperConvex hclosed.1.2 hclosed.2]
  have hS_ne : S.Nonempty := by
    refine ⟨0, ?_, (orthogonalComplement n L).zero_mem⟩
    change l1Norm (0 : Fin n → ℝ) ≤ 1
    simp [l1Norm_eq_sum_abs]
  have hS_eq : S = {p : Fin n → ℝ | (∑ j, |p j|) ≤ 1} ∩
      (orthogonalComplement n L : Set (Fin n → ℝ)) := by
    simp only [S, l1Norm_eq_sum_abs]
  funext x
  rw [hdist, ← hS_eq]
  exact EReal.coe_injective
    ((congrFun hbiconj x).symm.trans
      (fenchelConjugate_extendedIndicator_eq_coe_supportFunction S x hS_ne
        (SupportFunction.bddAbove_dotProduct_l1UnitBall_inter _ x)))

end ERealConvex
