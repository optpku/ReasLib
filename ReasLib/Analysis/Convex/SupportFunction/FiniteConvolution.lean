/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.FiniteConvolution
public import ReasLib.Analysis.Convex.Conjugate.Indicator
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.Conjugate.Sum
import ReasLib.Analysis.Convex.InfimalConvolution.Indicator
import ReasLib.Analysis.Convex.ProperFunctionOn

/-!
# Support functions of finite sums and intersections

Coordinate support takes finite Minkowski sums to pointwise sums. For a
finite family of nonempty convex sets, the support of the intersection
of their closures is the convex-function closure of the infimal
convolution of their support functions.

A common relative interior point gives the infimal convolution formula
for the intersection itself, with attainment at each finite value.
For a nonempty family, an attaining decomposition also exists at
value `⊤`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped BigOperators Pointwise

/-- Coordinate support takes finite Minkowski sums to sums of support functions. -/
theorem SupportFunction.coordinate_fin_sum {n m : ℕ} (C : Fin m → Set (Fin n → ℝ)) :
    coordinate (∑ i, C i) = fun p ↦ ∑ i, coordinate (C i) p := by
  rw [← ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate,
    ← infimalConvolutionFamily_extendedIndicator, ERealConvex.conjugate_infimalConvolutionFamily]
  · funext p
    exact Finset.sum_congr rfl fun i _ ↦ congrFun
      (ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate (C i)) p
  · intro i x
    by_cases hx : x ∈ C i <;> simp [hx]

/-- The closed hull of the indicator of a nonempty convex set indicates its closure. -/
theorem convexFunctionClosure_extendedIndicator {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C) (hne : C.Nonempty) :
    convexFunctionClosure (extendedIndicator C) = extendedIndicator (closure C) := by
  rw [← ERealConvex.biconjugate_eq_convexFunctionClosure
    (properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hC hne).1,
    fenchelConjugate_biconjugate_eq_clConv, ERealConvex.clConv_extendedIndicator C hC]

/-- Support of an intersection of closures equals the closed infimal convolution
of the support functions of the nonempty convex sets. -/
theorem SupportFunction.coordinate_iInter_closures {n m : ℕ}
    (C : Fin m → Set (Fin n → ℝ)) (hC : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (C i).Nonempty) :
    coordinate (⋂ i, closure (C i)) =
      convexFunctionClosure (infimalConvolutionFamily fun i ↦ coordinate (C i)) := by
  have h := ERealConvex.conjugate_sum_closures_eq_closure_infConv (fun i ↦ extendedIndicator (C i))
    (fun i ↦ properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty (hC i) (hne i))
  have hc (i : Fin m) (x : Fin n → ℝ) := congrFun (convexFunctionClosure_extendedIndicator (C i) (hC i) (hne i)) x
  simpa only [hc, sum_extendedIndicator_eq_iInter, ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate] using h

namespace SupportFunction

/-- For nonempty convex sets with a common relative-interior point, the coordinate support
of the intersection is the infimal convolution of the component support functions. At each
dual vector the value is positive infinity or is attained by a decomposition of that vector. -/
theorem coordinate_iInter_eq_infConv_of_common_ri
    {n m : ℕ} (C : Fin m → Set (Fin n → ℝ)) (hC : ∀ i, Convex ℝ (C i))
    (hCne : ∀ i, (C i).Nonempty)
    (hri : (⋂ i : Fin m, euclideanRelativeInterior n (WithLp.ofLp ⁻¹' C i)).Nonempty) :
    coordinate (⋂ i, C i) = infimalConvolutionFamily (fun i => coordinate (C i)) ∧
      ∀ u : Fin n → ℝ,
        infimalConvolutionFamily (fun i => coordinate (C i)) u = ⊤ ∨
          ∃ v : Fin m → Fin n → ℝ, (∑ i, v i) = u ∧
            (∑ i, coordinate (C i) (v i)) =
              infimalConvolutionFamily (fun i => coordinate (C i)) u := by
  have hproper (i : Fin m) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty (hC i) (hCne i)
  have h := ERealConvex.conjugate_sum_eq_infConv_of_common_ri
    (fun i => extendedIndicator (C i)) hproper (by
      simpa only [effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator]
        using hri)
  rw [sum_extendedIndicator_eq_iInter C] at h
  have hcoord (i : Fin m) (x : Fin n → ℝ) :=
    congrFun (ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate (C i)) x
  simpa only [hcoord, ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate] using h

/-- For a positive number of nonempty convex sets with a common relative-interior point,
the support of their intersection is the infimal convolution of the component support
functions, with an attaining decomposition at every dual vector, including at value `⊤`. -/
theorem coordinate_iInter_eq_infConv_attained_of_common_ri
    {n m : ℕ} (C : Fin m → Set (Fin n → ℝ)) (hC : ∀ i, Convex ℝ (C i))
    (hCne : ∀ i, (C i).Nonempty)
    (hri : (⋂ i : Fin m, euclideanRelativeInterior n (WithLp.ofLp ⁻¹' C i)).Nonempty)
    (hm : 0 < m) :
    coordinate (⋂ i, C i) = infimalConvolutionFamily (fun i => coordinate (C i)) ∧
      ∀ u : Fin n → ℝ,
        ∃ v : Fin m → Fin n → ℝ, (∑ i, v i) = u ∧
          (∑ i, coordinate (C i) (v i)) =
            infimalConvolutionFamily (fun i => coordinate (C i)) u := by
  obtain ⟨heq, hattain⟩ := coordinate_iInter_eq_infConv_of_common_ri C hC hCne hri
  refine ⟨heq, fun u => ?_⟩
  rcases hattain u with htop | hatt
  · obtain ⟨v, hsum, hvalue⟩ :=
      infimalConvolutionFamily_attains_of_eq_top ⟨(⟨0, hm⟩ : Fin m)⟩ u htop
    exact ⟨v, hsum, hvalue.symm⟩
  · exact hatt

end SupportFunction
