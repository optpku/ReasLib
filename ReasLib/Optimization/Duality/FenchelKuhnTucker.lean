/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Concave.FenchelYoung
public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
public import ReasLib.Analysis.Convex.FunctionClosure.Concave
public import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
import ReasLib.Analysis.Convex.ProperFunctionOn.LinearPrecomp
public import ReasLib.Analysis.Convex.Subdifferential.LinearPrecomp
public import ReasLib.Analysis.Convex.Subdifferential.Supergradient
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint
public import ReasLib.Data.EReal.Operations

/-!
# Fenchel–Kuhn–Tucker conditions

For a closed proper convex function `f`, a closed proper concave function
`g`, and a linear map `A`, the primal objective is `x ↦ f x - g (A x)`.
The Fenchel–Kuhn–Tucker conditions pair a convex Fenchel–Young equality for
`f` at the adjoint multiplier with a concave Fenchel–Young equality for
`g` at `A x`. Together they characterize primal and dual attainment at a
common value.

When the relative interiors of the effective domains of `f` and `-g` meet
along `A`, a primal point is a minimizer exactly when it has such a
multiplier. For the identity map the conditions can also be expressed using
the subdifferential of `f` and the superdifferential of the concave
conjugate of `g`.
-/

@[expose] public section

open scoped Pointwise

namespace ERealConvex

/-- A primal point and multiplier satisfy the Fenchel Kuhn–Tucker conditions when both the
convex and concave Fenchel–Young equalities hold, using the adjoint multiplier for `f`. -/
def SatisfiesFenchelKuhnTuckerConditions {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (x : Fin n → ℝ) (uStar : Fin m → ℝ) : Prop :=
  FenchelYoungEqualityAt f x (A.coordinateAdjoint uStar) ∧
    ConcaveFenchelYoungEqualityAt g (A x) uStar

private lemma sum_le_of_pointwise_value_eq {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (x : Fin n → ℝ) (uStar : Fin m → ℝ)
    (hPoint :
      f x - g (A x) =
        concaveConjugate g uStar -
          fenchelConjugate f (A.coordinateAdjoint uStar)) :
    f x + fenchelConjugate f (A.coordinateAdjoint uStar) ≤
      g (A x) + concaveConjugate g uStar := by
  let fStar := fenchelConjugate f (A.coordinateAdjoint uStar)
  let gStar := concaveConjugate g uStar
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hgx_ne_top : g (A x) ≠ (⊤ : EReal) := by
    have hNegg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -(g y)) := by
      exact hg
    simpa using hNegg.2.2 (A x) (by simp)
  have hprimal_ne_bot : f x - g (A x) ≠ (⊥ : EReal) := by
    have hneg_gx_ne_bot : -(g (A x)) ≠ (⊥ : EReal) := by
      simpa using hgx_ne_top
    simpa [sub_eq_add_neg] using EReal.add_ne_bot_iff.mpr ⟨hfx_ne_bot, hneg_gx_ne_bot⟩
  have hfStar_ne_bot : fStar ≠ (⊥ : EReal) := by
    exact
      (proper_fenchelConjugate_of_proper (n := n) (f := f) hf).2.2
        (A.coordinateAdjoint uStar) (by simp)
  have hgStar_ne_top : gStar ≠ (⊤ : EReal) := by
    let hNegg : (Fin m → ℝ) → EReal := fun y => -(g y)
    have hhNegg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) hNegg := by
      simpa [hNegg] using hg
    have hconj_ne_bot : fenchelConjugate hNegg (-uStar) ≠ (⊥ : EReal) := by
      exact (proper_fenchelConjugate_of_proper (n := m) (f := hNegg) hhNegg).2.2 (-uStar) (by simp)
    simpa [gStar, hNegg, concaveConjugate_eq_neg_fenchelConjugate] using hconj_ne_bot
  have hdual_ne_top :
      gStar - fStar ≠ (⊤ : EReal) := by
    cases hsf : fStar with
    | bot =>
        exact (hfStar_ne_bot hsf).elim
    | coe a =>
        cases hsg : gStar with
        | bot =>
            simp [hsg, hsf]
        | coe b =>
            intro htop
            have hEq : ((↑b : EReal) - (↑a : EReal)) = (((b - a : ℝ) : EReal)) := by
              simp [EReal.coe_sub]
            rw [hEq] at htop
            exact EReal.coe_ne_top (b - a) htop
        | top =>
            exact (hgStar_ne_top hsg).elim
    | top =>
        simpa [hsf] using hgStar_ne_top
  have hfStar_ne_top : fStar ≠ (⊤ : EReal) := by
    intro hfStar_top
    have hdual_bot : gStar - fStar = (⊥ : EReal) := by
      simpa [hfStar_top] using rfl
    exact hprimal_ne_bot (hPoint.trans hdual_bot)
  have hfx_le :
      f x ≤ (gStar - fStar) + g (A x) := by
    exact
      (EReal.sub_le_iff_le_add (Or.inr hdual_ne_top) (Or.inl hgx_ne_top)).1
        (le_of_eq hPoint)
  have hfx_le' :
      f x ≤ (g (A x) + gStar) - fStar := by
    simpa [fStar, gStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hfx_le
  exact
    (EReal.le_sub_iff_add_le (Or.inl hfStar_ne_bot) (Or.inl hfStar_ne_top)).1
      hfx_le'

private lemma primal_le_dual_of_sum_le {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (x : Fin n → ℝ) (uStar : Fin m → ℝ)
    (hSum :
      f x + fenchelConjugate f (A.coordinateAdjoint uStar) ≤
        g (A x) + concaveConjugate g uStar) :
    f x - g (A x) ≤
      concaveConjugate g uStar -
        fenchelConjugate f (A.coordinateAdjoint uStar) := by
  let fStar := fenchelConjugate f (A.coordinateAdjoint uStar)
  let gStar := concaveConjugate g uStar
  have hNegg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -(g y)) := by
    exact hg
  have hgx_ne_top : g (A x) ≠ (⊤ : EReal) := by
    simpa using hNegg.2.2 (A x) (by simp)
  have hfStar_ne_bot : fStar ≠ (⊥ : EReal) := by
    exact
      (proper_fenchelConjugate_of_proper (n := n) (f := f) hf).2.2
        (A.coordinateAdjoint uStar) (by simp)
  have hgStar_ne_top : gStar ≠ (⊤ : EReal) := by
    let hNegg' : (Fin m → ℝ) → EReal := fun y => -(g y)
    have hhNegg' : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) hNegg' := by
      simpa [hNegg'] using hg
    have hconj_ne_bot : fenchelConjugate hNegg' (-uStar) ≠ (⊥ : EReal) := by
      exact (proper_fenchelConjugate_of_proper (n := m) (f := hNegg') hhNegg').2.2 (-uStar) (by simp)
    simpa [gStar, hNegg', concaveConjugate_eq_neg_fenchelConjugate] using hconj_ne_bot
  have hfStar_ne_top : fStar ≠ (⊤ : EReal) := by
    intro hfStar_top
    have hLeftTop : f x + fStar = (⊤ : EReal) := by
      simpa [hfStar_top] using EReal.add_top_of_ne_bot (hf.2.2 x (by simp))
    have hTopLe : (⊤ : EReal) ≤ g (A x) + gStar := by
      calc
        (⊤ : EReal) = f x + fStar := hLeftTop.symm
        _ ≤ g (A x) + gStar := by simpa [fStar, gStar] using hSum
    have hRightTop : g (A x) + gStar = (⊤ : EReal) := by
      exact top_unique hTopLe
    cases hsg : gStar with
    | bot =>
        simp [hsg] at hRightTop
    | coe b =>
        cases hgx : g (A x) with
        | bot =>
            simp [hgx, hsg] at hRightTop
        | coe c =>
            have hEq : (((c + b : ℝ) : EReal)) = (⊤ : EReal) := by
              simpa [hgx, hsg] using hRightTop
            exact EReal.coe_ne_top (c + b) hEq
        | top =>
            exact (hgx_ne_top hgx).elim
    | top =>
        exact (hgStar_ne_top hsg).elim
  have hdual_ne_top : gStar - fStar ≠ (⊤ : EReal) := by
    cases hsf : fStar with
    | bot =>
        exact (hfStar_ne_bot hsf).elim
    | coe a =>
        cases hsg : gStar with
        | bot =>
            simp [hsg, hsf]
        | coe b =>
            intro htop
            have hEq : ((↑b : EReal) - (↑a : EReal)) = (((b - a : ℝ) : EReal)) := by
              simp [EReal.coe_sub]
            rw [hEq] at htop
            exact EReal.coe_ne_top (b - a) htop
        | top =>
            exact (hgStar_ne_top hsg).elim
    | top =>
        exact (hfStar_ne_top hsf).elim
  have hfx_le :
      f x ≤ (g (A x) + gStar) - fStar := by
    exact
      (EReal.le_sub_iff_add_le (Or.inl hfStar_ne_bot) (Or.inl hfStar_ne_top)).2 hSum
  have hfx_le' :
      f x ≤ (gStar - fStar) + g (A x) := by
    simpa [fStar, gStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hfx_le
  exact
    (EReal.sub_le_iff_le_add (Or.inr hdual_ne_top) (Or.inl hgx_ne_top)).2
      hfx_le'

private lemma dual_le_primal_of_sum_le {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (x : Fin n → ℝ) (uStar : Fin m → ℝ)
    (hSum :
      g (A x) + concaveConjugate g uStar ≤
        f x + fenchelConjugate f (A.coordinateAdjoint uStar)) :
    concaveConjugate g uStar -
        fenchelConjugate f (A.coordinateAdjoint uStar) ≤
      f x - g (A x) := by
  let fStar := fenchelConjugate f (A.coordinateAdjoint uStar)
  let gStar := concaveConjugate g uStar
  have hNegg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -(g y)) := by
    exact hg
  have hgx_ne_top : g (A x) ≠ (⊤ : EReal) := by
    simpa using hNegg.2.2 (A x) (by simp)
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hfStar_ne_bot : fStar ≠ (⊥ : EReal) := by
    exact
      (proper_fenchelConjugate_of_proper (n := n) (f := f) hf).2.2
        (A.coordinateAdjoint uStar) (by simp)
  by_cases hgx_bot : g (A x) = (⊥ : EReal)
  · have hTop : f x - g (A x) = (⊤ : EReal) := by
      simpa [sub_eq_add_neg, hgx_bot] using EReal.add_top_of_ne_bot hfx_ne_bot
    rw [hTop]
    exact le_top
  · have hgx_ne_bot : g (A x) ≠ (⊥ : EReal) := hgx_bot
    have hAddLe :
        (g (A x) + gStar) - fStar ≤ f x := by
      exact
        (EReal.sub_le_iff_le_add (Or.inl hfStar_ne_bot) (Or.inr hfx_ne_bot)).2
          (by simpa [fStar, gStar, add_assoc, add_left_comm, add_comm] using hSum)
    have hPoint :
        gStar - fStar ≤ f x - g (A x) := by
      exact
        (EReal.le_sub_iff_add_le (Or.inl hgx_ne_bot) (Or.inl hgx_ne_top)).2
          (by simpa [fStar, gStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hAddLe)
    simpa [fStar, gStar] using hPoint

/-- For closed proper convex `f` and closed proper concave `g`, the primal point and dual
multiplier attain the infimum and supremum with a common value exactly when they satisfy the
Fenchel Kuhn–Tucker conditions for the linear map `A`. -/
theorem fenchelComposite_optimality_iff_kuhnTucker {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (hg_closed : ClosedConcaveFunction g)
    (x : Fin n → ℝ) (uStar : Fin m → ℝ) :
    let dualObj : (Fin m → ℝ) → EReal :=
      fun v =>
        concaveConjugate g v -
          fenchelConjugate f (A.coordinateAdjoint v)
    (f x - g (A x) = (⨅ z, f z - g (A z)) ∧
      (⨅ z, f z - g (A z)) =
        (⨆ v : Fin m → ℝ, dualObj v) ∧
      (⨆ v : Fin m → ℝ, dualObj v) =
        dualObj uStar) ↔
      SatisfiesFenchelKuhnTuckerConditions A f g x uStar := by
  let dualObj : (Fin m → ℝ) → EReal := fun v =>
    concaveConjugate g v -
      fenchelConjugate f (A.coordinateAdjoint v)
  let primalObj : (Fin n → ℝ) → EReal := fun z => f z - g (A z)
  let _ := hf_closed
  let _ := hg_closed
  have hWeakDuality : ∀ z v, dualObj v ≤ primalObj z := by
    intro z v
    apply dual_le_primal_of_sum_le A f g hf hg z v
    refine (concaveFenchelYoung_le g hg (A z) v).trans ?_
    rw [A.dotProduct_coordinateAdjoint]
    exact (fenchelYoung_and_eq_iff_subgradient f hf z (A.coordinateAdjoint v)).1
  constructor
  · rintro ⟨hxInf, hInfSup, hSupu⟩
    have hPoint : primalObj x = dualObj uStar := by
      exact hxInf.trans (hInfSup.trans hSupu)
    have hSumLe :
        f x + fenchelConjugate f (A.coordinateAdjoint uStar) ≤
          g (A x) + concaveConjugate g uStar :=
      sum_le_of_pointwise_value_eq
        (A := A) (f := f) (g := g) hf hg x uStar hPoint
    have hDot :
        (((dotProduct x (A.coordinateAdjoint uStar) : ℝ)) : EReal) =
          (((dotProduct (A x) uStar : ℝ)) : EReal) := by
      rw [A.dotProduct_coordinateAdjoint]
    have hConc :
        g (A x) + concaveConjugate g uStar ≤ ((dotProduct (A x) uStar : ℝ) : EReal) :=
      concaveFenchelYoung_le (g := g) hg (A x) uStar
    have hConv :
        ((dotProduct (A x) uStar : ℝ) : EReal) ≤
          f x + fenchelConjugate f (A.coordinateAdjoint uStar) := by
      simpa [hDot] using
        (fenchelYoung_and_eq_iff_subgradient
          f hf x (A.coordinateAdjoint uStar)).1
    have hConvEq :
        f x + fenchelConjugate f (A.coordinateAdjoint uStar) =
          ((dotProduct (A x) uStar : ℝ) : EReal) := by
      apply le_antisymm
      · exact le_trans hSumLe hConc
      · exact hConv
    have hConcEq :
        g (A x) + concaveConjugate g uStar =
          ((dotProduct (A x) uStar : ℝ) : EReal) := by
      apply le_antisymm
      · exact hConc
      · exact le_trans hConv hSumLe
    constructor
    · simpa [FenchelYoungEqualityAt, hDot] using hConvEq
    · simpa [ConcaveFenchelYoungEqualityAt] using hConcEq
  · rintro ⟨hKTf, hKTg⟩
    have hSumEq :
        f x + fenchelConjugate f (A.coordinateAdjoint uStar) =
          g (A x) + concaveConjugate g uStar := by
      have hDot :
          (((dotProduct x (A.coordinateAdjoint uStar) : ℝ)) : EReal) =
            (((dotProduct (A x) uStar : ℝ)) : EReal) := by
        rw [A.dotProduct_coordinateAdjoint]
      rw [hKTf, hDot, hKTg]
    have hPointLe :
        primalObj x ≤ dualObj uStar :=
      primal_le_dual_of_sum_le
        (A := A) (f := f) (g := g) hf hg x uStar (le_of_eq hSumEq)
    have hPointEq : primalObj x = dualObj uStar := by
      exact le_antisymm hPointLe (hWeakDuality x uStar)
    have hInfLePoint : (⨅ z, primalObj z) ≤ primalObj x := by
      exact iInf_le primalObj x
    have hSupGePoint : dualObj uStar ≤ ⨆ v : Fin m → ℝ, dualObj v :=
      le_iSup dualObj uStar
    have hSupLeInf :
        (⨆ v : Fin m → ℝ, dualObj v) ≤ (⨅ z, primalObj z) := by
      refine le_iInf ?_
      intro z
      refine iSup_le ?_
      intro v
      exact hWeakDuality z v
    have hInfEqSup :
        (⨅ z, primalObj z) = (⨆ v : Fin m → ℝ, dualObj v) := by
      apply le_antisymm
      · calc
          (⨅ z, primalObj z) ≤ primalObj x := hInfLePoint
          _ = dualObj uStar := hPointEq
          _ ≤ ⨆ v : Fin m → ℝ, dualObj v := hSupGePoint
      · exact hSupLeInf
    have hPointEqInf : primalObj x = (⨅ z, primalObj z) := by
      apply le_antisymm
      · rw [hPointEq]
        exact le_trans hSupGePoint hSupLeInf
      · exact hInfLePoint
    have hSupEqPoint : (⨆ v : Fin m → ℝ, dualObj v) = dualObj uStar := by
      apply le_antisymm
      · calc
          (⨆ v : Fin m → ℝ, dualObj v) = (⨅ z, primalObj z) := hInfEqSup.symm
          _ = primalObj x := hPointEqInf.symm
          _ = dualObj uStar := hPointEq
          _ ≤ dualObj uStar := le_rfl
      · exact hSupGePoint
    refine ⟨?_, ?_, ?_⟩
    · simpa [primalObj] using hPointEqInf
    · exact hInfEqSup
    · simpa [dualObj] using hSupEqPoint

/-- If `A x₀` lies in the relative interior of the effective domain of `-g`, then `x₀`
lies in the relative interior of the effective domain of `x ↦ -g (A x)`. -/
private lemma mem_ri_effectiveDomain_neg_comp {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (g : (Fin m → ℝ) → EReal)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    {x0 : Fin n → ℝ}
    (hAx0 :
      A x0 ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ (fun y => -g y))) :
    x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun y => -(g (A y)))) := by
  let h : (Fin m → ℝ) → EReal := fun y => -(g y)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) h := by
    simpa [h] using hg
  have hAx0riH :
      A x0 ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ h) := by
    exact hAx0
  let e_n := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let e_m := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m))
  let A_e : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m) :=
    (e_m.symm.toLinearMap).comp (A.comp e_n.toLinearMap)
  have hri :
      ∃ x : Fin n → ℝ,
        e_m.symm (A x) ∈
          euclideanRelativeInterior m (Set.image e_m.symm (effectiveDomain Set.univ h)) := by
    refine ⟨x0, ?_⟩
    exact
      (mem_euclideanRelativeInterior_fin_iff (n := m) (C := effectiveDomain Set.univ h)
        (x := A x0)).1 hAx0riH
  have hri_eq :
      euclideanRelativeInterior n
          (Set.image e_n.symm (effectiveDomain Set.univ (fun x => h (A x)))) =
        A_e ⁻¹' euclideanRelativeInterior m (Set.image e_m.symm (effectiveDomain Set.univ h)) := by
    simpa [e_n, e_m, A_e] using
      (ri_effectiveDomain_preimage_linearMap (hgproper := hh) (A := A) hri)
  have hx0_pre :
      e_n.symm x0 ∈
        A_e ⁻¹' euclideanRelativeInterior m (Set.image e_m.symm (effectiveDomain Set.univ h)) := by
    change e_m.symm (A (e_n (e_n.symm x0))) ∈
      euclideanRelativeInterior m (Set.image e_m.symm (effectiveDomain Set.univ h))
    rw [e_n.apply_symm_apply]
    exact mem_euclideanRelativeInterior_fin_iff.mp hAx0riH
  have hx0_ri :
      e_n.symm x0 ∈
        euclideanRelativeInterior n
          (Set.image e_n.symm (effectiveDomain Set.univ (fun x => h (A x)))) := by
    rw [hri_eq]
    exact hx0_pre
  exact
    (mem_euclideanRelativeInterior_fin_iff (n := n)
      (C := effectiveDomain Set.univ (fun x => h (A x))) (x := x0)).2 hx0_ri

/-- The dual pullback of the functional represented by `-uStar` is represented by the
negative coordinate adjoint of `uStar`. -/
private lemma dualMap_dotProductEquiv_neg {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (uStar : Fin m → ℝ) :
    A.dualMap (dotProductEquiv ℝ (Fin m) (-uStar)) =
      -dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) := by
  apply LinearMap.ext
  intro x
  change dotProduct (-uStar) (A x) = -dotProduct (A.coordinateAdjoint uStar) x
  rw [neg_dotProduct, dotProduct_comm uStar, A.dotProduct_coordinateAdjoint, dotProduct_comm x]

/-- If the relative interiors of the effective domains of `f` and `-g` meet along `A`, the
supporting slopes of `f - g ∘ A` are sums of slopes of `f` and dual pullbacks of slopes of `-g`. -/
lemma subgradientInequalitySet_sub_comp {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (hri : ∃ x0 : Fin n → ℝ,
      x0 ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
        A x0 ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ (fun y => -g y)))
    (x : Fin n → ℝ) :
    subgradientInequalitySet (fun y => f y - g (A y)) x =
      subgradientInequalitySet f x + A.dualMap '' subgradientInequalitySet (fun y => -(g y)) (A x) := by
  let h : (Fin m → ℝ) → EReal := fun y => -g y
  let pullback : (Fin n → ℝ) → EReal := fun z => h (A z)
  obtain ⟨x0, hx0, hAx0⟩ := hri
  have hriPullback : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain Set.univ pullback) := mem_ri_effectiveDomain_neg_comp A g hg hAx0
  have hAx0dom : A x0 ∈ effectiveDomain Set.univ h := by
    exact intrinsicInterior_subset
      (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hAx0)
  have hpullback : ProperConvexFunctionOn Set.univ pullback :=
    properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain A hg hAx0dom
  have hqual : (intrinsicInterior ℝ (effective_domain f) ∩
      intrinsicInterior ℝ (effective_domain pullback)).Nonempty := by
    exact ⟨x0, by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] using hx0, by
      simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
        effectiveDomain_univ_eq_effective_domain] using hriPullback⟩
  have hsumdom : (effective_domain (f + pullback)).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hqual
    have hfz := mem_effective_domain.mp (intrinsicInterior_subset hz)
    have hpz := mem_effective_domain.mp (intrinsicInterior_subset hz')
    exact ⟨z, mem_effective_domain.mpr
      (lt_top_iff_ne_top.mpr (EReal.add_ne_top (ne_of_lt hfz) (ne_of_lt hpz)))⟩
  have hfdom : (effective_domain f).Nonempty :=
    ⟨x0, intrinsicInterior_subset (show x0 ∈ intrinsicInterior ℝ (effective_domain f) by
      simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
        effectiveDomain_univ_eq_effective_domain] using hx0)⟩
  have hpdom : (effective_domain pullback).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hpullback
  have hsum := Subdifferential.add_eq_of_intrinsicInterior f pullback x
    (fun z => hf.2.2 z (by simp)) (fun z => hpullback.2.2 z (by simp))
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf.1)
    ((convexFunctionOn_univ_iff_is_convex_function pullback).mp hpullback.1) hqual
  have hchain : subgradientInequalitySet pullback x =
      A.dualMap '' subgradientInequalitySet h (A x) :=
    subgradientInequalitySet_precomp_eq_dualMap_image h A hg ⟨x0, hAx0⟩ x
  simp only [sub_eq_add_neg]
  change subgradientInequalitySet (f + pullback) x = _
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hsumdom, hsum,
    ← subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hfdom,
    ← subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hpdom, hchain]

/-- When the two relative interiors meet along `A`, the zero functional supports
`f - g ∘ A` from below at `x` exactly when `x` has a Fenchel Kuhn–Tucker multiplier. -/
private lemma zero_mem_subgradientInequalitySet_iff_exists_kuhnTucker {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (hri : ∃ x0 : Fin n → ℝ,
      x0 ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
        A x0 ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ (fun y => -g y)))
    (x : Fin n → ℝ) :
    (0 : Module.Dual ℝ (Fin n → ℝ)) ∈ subgradientInequalitySet (fun y => f y - g (A y)) x ↔
      ∃ uStar : Fin m → ℝ, SatisfiesFenchelKuhnTuckerConditions A f g x uStar := by
  constructor
  · intro hZero
    rw [subgradientInequalitySet_sub_comp (A := A) (f := f) (g := g)
      hf hg hri x] at hZero
    rcases (Set.mem_add).1 hZero with ⟨p, hp, r, hr, hsum⟩
    rcases hr with ⟨q, hq, rfl⟩
    let uNeg : Fin m → ℝ := (dotProductEquiv ℝ (Fin m)).symm q
    let uStar : Fin m → ℝ := -uNeg
    have hqEq : q = dotProductEquiv ℝ (Fin m) (-uStar) := by
      -- Normalize the codomain dual witness `q` into the coordinate vector `-u⋆`.
      simp [uStar, uNeg]
    have hpEq : p = dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) := by
      have hsum0 :
          p + A.dualMap (dotProductEquiv ℝ (Fin m) (-uStar)) = 0 := by
        rw [← hqEq]
        exact hsum
      have hsum' :
          p + -dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) = 0 := by
        rwa [dualMap_dotProductEquiv_neg (A := A) (uStar := uStar)] at hsum0
      have hpEq' := eq_neg_of_add_eq_zero_left hsum'
      simpa using hpEq'
    refine ⟨uStar, ?_⟩
    constructor
    · have hpE : IsEuclideanSubgradientAt f x ((dotProductEquiv ℝ (Fin n)).symm p) := by
        -- Translate the dual membership `p ∈ ∂f(x)` into the Euclidean subgradient form used by
        -- the Fenchel-Young theorem.
        change dotProductEquiv ℝ (Fin n) ((dotProductEquiv ℝ (Fin n)).symm p) ∈
          subgradientInequalitySet f x
        simpa using hp
      have hpFY : FenchelYoungEqualityAt f x ((dotProductEquiv ℝ (Fin n)).symm p) := by
        exact
          ((fenchelYoung_and_eq_iff_subgradient
            f hf x ((dotProductEquiv ℝ (Fin n)).symm p)).2).2 hpE
      simpa [hpEq] using hpFY
    · -- The codomain subgradient is already exactly the negated-dual statement from the concave
      -- Fenchel-Young bridge.
      exact
        (concaveFenchelYoung_eq_iff_neg_subgradient
          (g := g) hg (y := A x) (uStar := uStar)).2
          (by simpa [hqEq] using hq)
  · rintro ⟨uStar, hKTf, hKTg⟩
    rw [subgradientInequalitySet_sub_comp (A := A) (f := f) (g := g)
      hf hg hri x]
    have hpE : IsEuclideanSubgradientAt f x (A.coordinateAdjoint uStar) := by
      -- The primal Kuhn-Tucker equality is the Fenchel-Young equality for `f`, hence a
      -- Euclidean subgradient at `x`.
      exact
        ((fenchelYoung_and_eq_iff_subgradient
          f hf x (A.coordinateAdjoint uStar)).2).1 hKTf
    have hp :
        dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) ∈
          subgradientInequalitySet f x := by
      simpa [IsEuclideanSubgradientAt] using hpE
    have hq :
        dotProductEquiv ℝ (Fin m) (-uStar) ∈
          subgradientInequalitySet (fun y => -(g y)) (A x) := by
      -- The concave Kuhn-Tucker equality rewrites to the convex subgradient condition for `-g`.
      exact
        (concaveFenchelYoung_eq_iff_neg_subgradient
          (g := g) hg (y := A x) (uStar := uStar)).1 hKTg
    -- Assemble the two subgradients into a Minkowski-sum witness for `0`.
    refine (Set.mem_add).2 ?_
    refine ⟨dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar), hp,
      A.dualMap (dotProductEquiv ℝ (Fin m) (-uStar)), ?_, ?_⟩
    · exact ⟨dotProductEquiv ℝ (Fin m) (-uStar), hq, rfl⟩
    · calc
        dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) +
            A.dualMap (dotProductEquiv ℝ (Fin m) (-uStar)) =
            dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) +
              -dotProductEquiv ℝ (Fin n) (A.coordinateAdjoint uStar) := by
                rw [dualMap_dotProductEquiv_neg]
        _ = 0 := by simp

/-- For closed proper convex `f` and closed proper concave `g`, if their effective domains
meet along `A` in relative interior, a point minimizes `f - g ∘ A` exactly when it has a
Fenchel Kuhn–Tucker multiplier. -/
theorem fenchelComposite_minimizer_iff_exists_kuhnTucker {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (hg_closed : ClosedConcaveFunction g)
    (hri : ∃ x0 : Fin n → ℝ,
      x0 ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
        A x0 ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ (fun y => -g y)))
    (x : Fin n → ℝ) :
    f x - g (A x) = (⨅ z, f z - g (A z)) ↔
      ∃ uStar : Fin m → ℝ, SatisfiesFenchelKuhnTuckerConditions A f g x uStar := by
  have hmin : IsMinOn (fun z => f z - g (A z)) Set.univ x ↔
      f x - g (A x) = (⨅ z, f z - g (A z)) := by
    constructor
    · intro hx
      exact le_antisymm (le_iInf fun z => hx (Set.mem_univ z)) (iInf_le _ x)
    · intro hx z _
      exact hx.le.trans (iInf_le _ z)
  rw [← hmin, isMinOn_univ_iff_zero_mem_subgradientInequalitySet]
  exact zero_mem_subgradientInequalitySet_iff_exists_kuhnTucker A f g hf hg hri x

/-- For the identity map, the Fenchel Kuhn–Tucker conditions are subgradient membership for
`f` at the primal point and supergradient membership for the concave conjugate of `g` at the
dual point. -/
theorem fenchelIdentity_kuhnTucker_iff_differentials {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun y => -g y))
    (hg_closed : ClosedConcaveFunction g)
    (x xStar : Fin n → ℝ) :
    SatisfiesFenchelKuhnTuckerConditions
        (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) f g x xStar ↔
      dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x ∧
        dotProductEquiv ℝ (Fin n) x ∈ ERealFunction.superdifferentialAt (concaveConjugate g) xStar := by
  let _ := hf_closed
  let h : (Fin n → ℝ) → EReal := fun y => -(g y)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
    simpa [h] using hg
  have hhclosed : ERealFunction.ClosedConvexFunction h := by
    simpa [h, ClosedConcaveFunction] using hg_closed
  have hadj :
      ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).coordinateAdjoint xStar = xStar := by
    apply dotProduct_eq
    intro y
    calc
      _ = dotProduct y ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).coordinateAdjoint xStar) :=
        dotProduct_comm _ _
      _ = dotProduct y xStar := by
        rw [← LinearMap.dotProduct_coordinateAdjoint, LinearMap.id_apply]
      _ = _ := dotProduct_comm _ _
  have hf_iff :
      FenchelYoungEqualityAt f x xStar ↔
        dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x := by
    simpa [FenchelYoungEqualityAt, IsEuclideanSubgradientAt] using
      (fenchelYoung_and_eq_iff_subgradient f hf x xStar).2
  have hsuper_neg :
      dotProductEquiv ℝ (Fin n) x ∈
          ERealFunction.superdifferentialAt (concaveConjugate g) xStar ↔
        IsEuclideanSubgradientAt (fun u => -(concaveConjugate g u)) xStar (-x) := by
    change _ ↔ dotProductEquiv ℝ (Fin n) (-x) ∈
      subgradientInequalitySet (fun u => -concaveConjugate g u) xStar
    rw [ERealFunction.mem_superdifferentialAt_iff_neg_mem_subgradientInequalitySet,
      map_neg]
  have hneg_conj :
      IsEuclideanSubgradientAt (fun u => -(concaveConjugate g u)) xStar (-x) ↔
        IsEuclideanSubgradientAt (fenchelConjugate h) (-xStar) x := by
    simp only [h, concaveConjugate_eq_neg_fenchelConjugate, neg_neg]
    constructor
    · intro hs z
      have hpair :
          (dotProductEquiv ℝ (Fin n) (-x)) ((-z) - xStar) =
            (dotProductEquiv ℝ (Fin n) x) (z - (-xStar)) := by
        simp only [dotProductEquiv_apply_apply, dotProduct, Pi.neg_apply, Pi.sub_apply]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      simpa only [neg_neg, hpair] using hs (-z)
    · intro hs z
      have hpair :
          (dotProductEquiv ℝ (Fin n) x) ((-z) - (-xStar)) =
            (dotProductEquiv ℝ (Fin n) (-x)) (z - xStar) := by
        simp only [dotProductEquiv_apply_apply, dotProduct, Pi.neg_apply, Pi.sub_apply]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      simpa only [neg_neg, hpair] using hs (-z)
  have hconc_iff_hsub :
      ConcaveFenchelYoungEqualityAt g x xStar ↔
        IsEuclideanSubgradientAt h x (-xStar) := by
    simpa [h, IsEuclideanSubgradientAt] using
      (concaveFenchelYoung_eq_iff_neg_subgradient
        g hg x xStar)
  have hconc_iff_super :
      ConcaveFenchelYoungEqualityAt g x xStar ↔
        dotProductEquiv ℝ (Fin n) x ∈
          ERealFunction.superdifferentialAt (concaveConjugate g) xStar := by
    calc
      ConcaveFenchelYoungEqualityAt g x xStar ↔
          IsEuclideanSubgradientAt h x (-xStar) := hconc_iff_hsub
      _ ↔ IsEuclideanSubgradientAt (fenchelConjugate h) (-xStar) x :=
        mem_subgradient_iff_mem_conjugate_subgradient h hhclosed hh x (-xStar)
      _ ↔ IsEuclideanSubgradientAt
          (fun u => -(concaveConjugate g u)) xStar (-x) := hneg_conj.symm
      _ ↔ dotProductEquiv ℝ (Fin n) x ∈
          ERealFunction.superdifferentialAt (concaveConjugate g) xStar := hsuper_neg.symm
  rw [SatisfiesFenchelKuhnTuckerConditions, LinearMap.id_apply, hadj, hf_iff,
    hconc_iff_super]

end ERealConvex
