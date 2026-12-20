/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Restricted dual functions

At a finite feasible base point, the restricted dual function takes the supremum of an
affine gap over the feasible points where the objective is finite. The base point gives
a gap of zero. The scaled version moves the feasible set toward the base point along
line segments. For a real objective concave on the feasible set and a scale in `[0, 1]`,
the scaled value lies between zero and the scale times the unscaled value.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- At finite points `xBar` and `x` of `F`, the restricted dual maximand is the real affine gap
`s (xBar - x) + F(xBar) - F(x)`. -/
def restrictedDualMaximand
    (F : E → WithTop ℝ) (xBar : dom F) (s : StrongDual ℝ E) (x : dom F) : ℝ :=
  s ((xBar : E) - x) + withTopRealPart F xBar - withTopRealPart F x

/-- The restricted dual function of an `ℝ ∪ {+∞}`-valued function `F` with
respect to `(xBar, Q)` with `xBar ∈ Q ∩ dom F` is the supremum over the finite feasible points
`x ∈ Q ∩ dom F` of the affine gap `s (xBar - x) + F(xBar) - F(x)`. The feasible base point
makes the index set nonempty. The `WithTop ℝ` supremum equals the maximum when the affine gap
attains one. -/
def restrictedDualFunction
    (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) : StrongDual ℝ E → WithTop ℝ :=
  fun s ↦
    sSup <| Set.range fun x : ↥(Q ∩ dom F) ↦
      ((restrictedDualMaximand F ⟨xBar, xBar.2.2⟩ s ⟨x, x.2.2⟩ : ℝ) : WithTop ℝ)

/-- Evaluating the restricted dual function recovers the defining supremum over the finite feasible
points `x ∈ Q ∩ dom F`. -/
theorem restrictedDualFunction_apply
    (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (s : StrongDual ℝ E) :
    restrictedDualFunction Q F xBar s =
      sSup (Set.range fun x : ↥(Q ∩ dom F) ↦
        ((restrictedDualMaximand F ⟨xBar, xBar.2.2⟩ s ⟨x, x.2.2⟩ : ℝ) : WithTop ℝ)) :=
  rfl

/-- Given a feasible finite base point `xBar ∈ Q ∩ dom F` and a real scale `τ`, the scaled
restricted dual function of `F` is its restricted dual function over the affine image
`{(1 - τ) • xBar + τ • x | x ∈ Q}` with the same base point. At a continuous linear functional
`s`, it is the `WithTop ℝ` supremum of the real affine gap `s (xBar - y) + F(xBar) - F(y)` over
points `y` of that image where `F` is finite. The base point belongs to this index set for every
`τ`, and the supremum equals the maximum when the gap attains one. -/
def scaledRestrictedDualFunction
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (τ : ℝ) :
    StrongDual ℝ E → WithTop ℝ :=
  restrictedDualFunction ((fun y ↦ AffineMap.lineMap (xBar : E) y τ) '' Q) F
    ⟨xBar, ⟨⟨xBar, xBar.2.1, AffineMap.lineMap_same_apply (xBar : E) τ⟩, xBar.2.2⟩⟩

/-- Evaluating the scaled restricted dual function gives the supremum of the restricted dual
maximand over the intersection of the affine image of `Q` with the finite domain of `F`. -/
theorem scaledRestrictedDualFunction_apply
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (τ : ℝ) (s : StrongDual ℝ E) :
    scaledRestrictedDualFunction Q F xBar τ s =
      sSup (Set.range fun y : ↥(((fun z ↦ AffineMap.lineMap (xBar : E) z τ) '' Q) ∩ dom F) ↦
        ((restrictedDualMaximand F ⟨xBar, xBar.2.2⟩ s ⟨y, y.2.2⟩ : ℝ) : WithTop ℝ)) :=
  rfl

/-- At a finite base point, the restricted dual maximand vanishes on the diagonal. -/
private lemma restrictedDualMaximand_self_eq_zero
    {F : E → WithTop ℝ} (xBar : dom F) (s : StrongDual ℝ E) :
    restrictedDualMaximand F xBar s xBar = 0 := by
  simp [restrictedDualMaximand]

/-- The restricted dual value at any continuous linear functional is nonnegative, since the
finite feasible base point contributes a zero affine gap to the supremum. -/
theorem restrictedDualFunction_nonneg
    (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (s : StrongDual ℝ E) :
    0 ≤ restrictedDualFunction Q F xBar s := by
  rw [restrictedDualFunction_apply]
  refine le_csSup ⟨⊤, fun _ _ ↦ le_top⟩ ⟨xBar, ?_⟩
  have hxBarDom : (xBar : E) ∈ dom F := xBar.2.2
  let xBarFinite : dom F := ⟨xBar, hxBarDom⟩
  have hzero : restrictedDualMaximand F xBarFinite s xBarFinite = 0 :=
    restrictedDualMaximand_self_eq_zero xBarFinite s
  change (↑(restrictedDualMaximand F xBarFinite s xBarFinite) : WithTop ℝ) =
    (↑(0 : ℝ) : WithTop ℝ)
  exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) hzero

end

section

universe u

/-- The `WithTop` lift of a real-valued function is finite everywhere. -/
private lemma mem_realLift_domain {E : Type u} {F : E → ℝ} (x : E) :
    x ∈ withTopEffectiveDomain (fun y ↦ (F y : WithTop ℝ)) := by
  simp [withTopEffectiveDomain]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base point always belongs to its contracted feasible image. -/
private lemma self_mem_lineMap_image
    {Q : Set E} {xBar : E} (hxBar : xBar ∈ Q) (τ : ℝ) :
    xBar ∈ (fun z ↦ AffineMap.lineMap xBar z τ) '' Q := by
  -- Contracting the segment from `xBar` to itself leaves the base point unchanged.
  refine ⟨xBar, hxBar, ?_⟩
  simp

/-- Every contracted affine gap is bounded by `τ` times the original
affine gap. -/
private lemma restrictedDualMaximand_lineMap_le_smul
    {Q : Set E} {F : E → ℝ} (hF : ConcaveOn ℝ Q F)
    {xBar x : E} (hxBar : xBar ∈ Q) (hx : x ∈ Q)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (s : StrongDual ℝ E) :
    s (xBar - AffineMap.lineMap xBar x τ) + F xBar - F (AffineMap.lineMap xBar x τ) ≤
      τ * (s (xBar - x) + F xBar - F x) := by
  have hτ_nonneg : 0 ≤ τ := hτ.1
  have h_one_sub_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hconcave :
      (1 - τ) * F xBar + τ * F x ≤ F (AffineMap.lineMap xBar x τ) := by
    -- Concavity controls the function value at the contracted point on the segment.
    simpa [AffineMap.lineMap_apply_module, smul_eq_mul] using
      hF.2 hxBar hx h_one_sub_nonneg hτ_nonneg (sub_add_cancel 1 τ)
  have hlinear :
      s (xBar - AffineMap.lineMap xBar x τ) = τ * s (xBar - x) := by
    -- The displacement from `xBar` to the contracted point is exactly `τ • (xBar - x)`.
    calc
      s (xBar - AffineMap.lineMap xBar x τ) = s (τ • (xBar - x)) := by
        congr 1
        simpa using AffineMap.left_vsub_lineMap xBar x τ
      _ = τ * s (xBar - x) := by
        simp [smul_eq_mul]
  -- Combine the linear scaling with the concavity estimate for the function-value gap.
  rw [hlinear]
  linarith

/-- The scaled restricted dual function is bounded above by `τ` times the
unscaled restricted dual function. -/
private lemma scaledRestrictedDualFunction_le_mul_restrictedDualFunction
    {Q : Set E} {F : E → ℝ} (hF : ConcaveOn ℝ Q F)
    (xBarSub : ↥(Q ∩ withTopEffectiveDomain (fun x ↦ (F x : WithTop ℝ))))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (s : StrongDual ℝ E) :
    scaledRestrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ)) xBarSub τ s ≤
      (τ : WithTop ℝ) * restrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ)) xBarSub s := by
  let scaledSet : Set (WithTop ℝ) :=
    Set.range fun y :
      ↥(((fun z ↦ AffineMap.lineMap (xBarSub : E) z τ) '' Q) ∩
        withTopEffectiveDomain (fun z ↦ (F z : WithTop ℝ))) ↦
        ((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
          ⟨y, y.2.2⟩ : ℝ) : WithTop ℝ)
  have hscaled_nonempty : scaledSet.Nonempty := by
    let ySub :
        ↥(((fun z ↦ AffineMap.lineMap (xBarSub : E) z τ) '' Q) ∩
          withTopEffectiveDomain (fun x ↦ (F x : WithTop ℝ))) :=
      ⟨xBarSub, ⟨self_mem_lineMap_image xBarSub.2.1 τ, mem_realLift_domain (xBarSub : E)⟩⟩
    exact ⟨_, ⟨ySub, rfl⟩⟩
  rw [scaledRestrictedDualFunction_apply]
  change sSup scaledSet ≤
    (τ : WithTop ℝ) * restrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ)) xBarSub s
  refine csSup_le hscaled_nonempty ?_
  rintro _ ⟨y, rfl⟩
  rcases y.2.1 with ⟨x, hxQ, hyEq⟩
  have hy : (y : E) = AffineMap.lineMap (xBarSub : E) x τ := by
    simpa using hyEq.symm
  have hxDom : x ∈ withTopEffectiveDomain (fun z ↦ (F z : WithTop ℝ)) :=
    mem_realLift_domain x
  let xSub : ↥(Q ∩ withTopEffectiveDomain (fun z ↦ (F z : WithTop ℝ))) := ⟨x, ⟨hxQ, hxDom⟩⟩
  have hpointwise :
      s ((xBarSub : E) - y) + F xBarSub - F y ≤
        τ * (s ((xBarSub : E) - x) + F xBarSub - F x) := by
    rw [hy]
    exact restrictedDualMaximand_lineMap_le_smul hF xBarSub.2.1 hxQ hτ s
  have hpointwise_withTop :
      (((s ((xBarSub : E) - y) + F xBarSub - F y : ℝ) : WithTop ℝ)) ≤
        (τ : WithTop ℝ) *
          (((s ((xBarSub : E) - x) + F xBarSub - F x : ℝ) : WithTop ℝ)) := by
    exact_mod_cast hpointwise
  have hx_le :
      (((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
          ⟨x, hxDom⟩ : ℝ) : WithTop ℝ)) ≤
        restrictedDualFunction Q (fun z ↦ (F z : WithTop ℝ)) xBarSub s := by
    -- The unscaled supremum dominates the value at every feasible comparison point.
    rw [restrictedDualFunction_apply]
    have hunscaled_bddAbove :
        BddAbove
          (Set.range fun y : ↥(Q ∩ withTopEffectiveDomain (fun z ↦ (F z : WithTop ℝ))) ↦
            ((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
              ⟨y, y.2.2⟩ : ℝ) : WithTop ℝ)) := ⟨⊤, by
                intro b hb
                exact le_top⟩
    exact le_csSup hunscaled_bddAbove ⟨xSub, rfl⟩
  -- Push the pointwise contracted-gap estimate through the unscaled supremum.
  calc
    ((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
        ⟨y, y.2.2⟩ : ℝ) : WithTop ℝ) =
        (((s ((xBarSub : E) - y) + F xBarSub - F y : ℝ) : WithTop ℝ)) := by
      simp [restrictedDualMaximand, withTopRealPart, Function.comp_apply]
    _ ≤ (τ : WithTop ℝ) * (((s ((xBarSub : E) - x) + F xBarSub - F x : ℝ) : WithTop ℝ)) :=
      hpointwise_withTop
    _ = (τ : WithTop ℝ) *
          (((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
              ⟨x, hxDom⟩ : ℝ) : WithTop ℝ)) := by
      simp [restrictedDualMaximand, withTopRealPart, Function.comp_apply]
    _ ≤ (τ : WithTop ℝ) * restrictedDualFunction Q (fun z ↦ (F z : WithTop ℝ)) xBarSub s := by
      by_cases hτ_zero : τ = 0
      · simp [hτ_zero]
      · by_cases hsup_top :
            restrictedDualFunction Q (fun z ↦ (F z : WithTop ℝ)) xBarSub s = ⊤
        · have hτ_ne : (τ : WithTop ℝ) ≠ 0 := by exact_mod_cast hτ_zero
          rw [hsup_top, WithTop.mul_top hτ_ne]
          exact le_top
        · let r : ℝ :=
            (restrictedDualFunction Q (fun z ↦ (F z : WithTop ℝ)) xBarSub s).untop hsup_top
          have hsup_eq :
              ((r : ℝ) : WithTop ℝ) =
                restrictedDualFunction Q (fun z ↦ (F z : WithTop ℝ)) xBarSub s := by
            simp [r]
          have hx_le_real :
              restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
                  ⟨x, hxDom⟩ ≤
                r := by
            rw [← hsup_eq] at hx_le
            exact_mod_cast hx_le
          have hmul_real :
              τ *
                  restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
                    ⟨x, hxDom⟩ ≤
                τ * r :=
            mul_le_mul_of_nonneg_left hx_le_real hτ.1
          have hmul_withTop :
              (τ : WithTop ℝ) *
                  (((restrictedDualMaximand (fun z ↦ (F z : WithTop ℝ)) ⟨xBarSub, xBarSub.2.2⟩ s
                      ⟨x, hxDom⟩ : ℝ) : WithTop ℝ)) ≤
                (τ : WithTop ℝ) * ((r : ℝ) : WithTop ℝ) := by
            exact_mod_cast hmul_real
          simpa [hsup_eq] using hmul_withTop

/-- If the real-valued function `F` is concave on `Q`, the scaled restricted dual value of
its `WithTop` lift at a feasible base point `xBar` and scale `τ ∈ [0, 1]` lies between
`0` and `τ` times the unscaled restricted dual value at the same functional `s`. -/
theorem scaledRestrictedDualFunction_mem_Icc_of_concaveOn
    {Q : Set E} {F : E → ℝ} (hF : ConcaveOn ℝ Q F)
    {xBar : E} (hxBar : xBar ∈ Q) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (s : StrongDual ℝ E) :
    scaledRestrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ))
        ⟨xBar, by simp [hxBar, withTopEffectiveDomain]⟩ τ s ∈
      Set.Icc
        (0 : WithTop ℝ)
        (((τ : WithTop ℝ) *
          restrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ))
            ⟨xBar, by simp [hxBar, withTopEffectiveDomain]⟩ s)) := by
  let xBarSub : ↥(Q ∩ withTopEffectiveDomain (fun x ↦ (F x : WithTop ℝ))) :=
    ⟨xBar, hxBar, mem_realLift_domain xBar⟩
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · unfold scaledRestrictedDualFunction
    exact restrictedDualFunction_nonneg _ _ _ s
  · exact scaledRestrictedDualFunction_le_mul_restrictedDualFunction hF xBarSub hτ s

end
