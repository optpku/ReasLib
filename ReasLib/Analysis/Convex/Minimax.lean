/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.SaddlePoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Sion
public import Mathlib.Topology.UnitInterval

/-!
# Sion minimax and linearization weights

A continuous payoff that is convex in the minimizing variable and concave in the
maximizing variable has a saddle point on a product of nonempty compact convex
sets. Consequently the infimum of the slice suprema equals the supremum of the
slice infima. A subtype formulation gives an extended-real saddle point.

For two real objectives, a minimax linearization weight lies in the unit interval
and makes the extended-real infimum of their weighted average equal to the infimum
of their pointwise maximum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 3 (minimax linearization weights).
-/

public section

universe u v

namespace Sion

variable {X : Type u} {U : Type v}

variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
variable [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]

/-- A continuous convex-concave payoff attains a saddle point on a nonempty compact convex product. -/
theorem exists_saddlePointOn_of_continuousOn
    {P : Set X} {S : Set U} (hP_nonempty : P.Nonempty) (hS_nonempty : S.Nonempty)
    (hP_compact : IsCompact P) (hS_compact : IsCompact S)
    {Ψ : X → U → ℝ}
    (hΨ_cont : ContinuousOn (fun z : X × U ↦ Ψ z.1 z.2) (Set.prod P S))
    (hΨ_convex : ∀ u ∈ S, ConvexOn ℝ P (fun x ↦ Ψ x u))
    (hΨ_concave : ∀ x ∈ P, ConcaveOn ℝ S (fun u ↦ Ψ x u)) :
    ∃ x ∈ P, ∃ u ∈ S, IsSaddlePointOn P S Ψ x u := by
  let u0 : U := hS_nonempty.choose
  have hu0 : u0 ∈ S := hS_nonempty.choose_spec
  let x0 : X := hP_nonempty.choose
  have hx0 : x0 ∈ P := hP_nonempty.choose_spec
  have hP_convex : Convex ℝ P := (hΨ_convex u0 hu0).1
  have hS_convex : Convex ℝ S := (hΨ_concave x0 hx0).1
  have hcont_x : ∀ u ∈ S, ContinuousOn (fun x ↦ Ψ x u) P := by
    intro u hu
    simpa only [Function.comp_def] using
      hΨ_cont.comp
        (show ContinuousOn (fun x : X ↦ (x, u)) P from continuousOn_id.prodMk continuousOn_const)
        (show Set.MapsTo (fun x : X ↦ (x, u)) P (Set.prod P S) from
          fun x hx ↦ ⟨hx, hu⟩)
  have hcont_u : ∀ x ∈ P, ContinuousOn (fun u ↦ Ψ x u) S := by
    intro x hx
    simpa only [Function.comp_def] using
      hΨ_cont.comp
        (show ContinuousOn (fun u : U ↦ (x, u)) S from continuousOn_const.prodMk continuousOn_id)
        (show Set.MapsTo (fun u : U ↦ (x, u)) S (Set.prod P S) from
          fun u hu ↦ ⟨hx, hu⟩)
  exact Sion.exists_isSaddlePointOn
      hP_nonempty hP_convex hP_compact
      (fun u hu ↦ (hcont_x u hu).lowerSemicontinuousOn)
      (fun u hu ↦ (hΨ_convex u hu).quasiconvexOn)
      hS_convex hS_nonempty hS_compact
      (fun x hx ↦ (hcont_u x hx).upperSemicontinuousOn)
      (fun x hx ↦ (hΨ_concave x hx).quasiconcaveOn)

/-- For a jointly continuous real payoff `Ψ` on a product of nonempty compact sets `P` and `S`,
convex in the first variable and concave in the second, the infimum over `P` of the slice
suprema over `S` equals the supremum over `S` of the slice infima over `P`. -/
theorem minimax_of_continuousOn
    {P : Set X} {S : Set U} (hP_nonempty : P.Nonempty) (hS_nonempty : S.Nonempty)
    (hP_compact : IsCompact P) (hS_compact : IsCompact S)
    {Ψ : X → U → ℝ}
    (hΨ_cont : ContinuousOn (fun z : X × U ↦ Ψ z.1 z.2) (Set.prod P S))
    (hΨ_convex : ∀ u ∈ S, ConvexOn ℝ P (fun x ↦ Ψ x u))
    (hΨ_concave : ∀ x ∈ P, ConcaveOn ℝ S (fun u ↦ Ψ x u)) :
    sInf ((fun x ↦ sSup ((fun u ↦ Ψ x u) '' S)) '' P) =
      sSup ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S) := by
  have hcont_x : ∀ u ∈ S, ContinuousOn (fun x ↦ Ψ x u) P := by
    intro u hu
    simpa only [Function.comp_def] using
      hΨ_cont.comp
        (show ContinuousOn (fun x : X ↦ (x, u)) P from continuousOn_id.prodMk continuousOn_const)
        (show Set.MapsTo (fun x : X ↦ (x, u)) P (Set.prod P S) from
          fun x hx ↦ ⟨hx, hu⟩)
  have hcont_u : ∀ x ∈ P, ContinuousOn (fun u ↦ Ψ x u) S := by
    intro x hx
    simpa only [Function.comp_def] using
      hΨ_cont.comp
        (show ContinuousOn (fun u : U ↦ (x, u)) S from continuousOn_const.prodMk continuousOn_id)
        (show Set.MapsTo (fun u : U ↦ (x, u)) S (Set.prod P S) from
          fun u hu ↦ ⟨hx, hu⟩)
  obtain ⟨xStar, hxStar, uStar, huStar, hsaddle⟩ :=
    exists_saddlePointOn_of_continuousOn hP_nonempty hS_nonempty hP_compact hS_compact
      hΨ_cont hΨ_convex hΨ_concave
  have hupper_xStar : sSup ((fun u ↦ Ψ xStar u) '' S) = Ψ xStar uStar := by
    exact (show IsGreatest ((fun u ↦ Ψ xStar u) '' S) (Ψ xStar uStar) from by
      refine ⟨⟨uStar, huStar, rfl⟩, ?_⟩
      intro z hz
      rcases hz with ⟨u, hu, rfl⟩
      exact hsaddle xStar hxStar u hu).csSup_eq
  have hlower_uStar : sInf ((fun x ↦ Ψ x uStar) '' P) = Ψ xStar uStar := by
    exact (show IsLeast ((fun x ↦ Ψ x uStar) '' P) (Ψ xStar uStar) from by
      refine ⟨⟨xStar, hxStar, rfl⟩, ?_⟩
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      exact hsaddle x hx uStar huStar).csInf_eq
  have hupper_least :
      IsLeast ((fun x ↦ sSup ((fun u ↦ Ψ x u) '' S)) '' P) (Ψ xStar uStar) := by
    refine ⟨⟨xStar, hxStar, hupper_xStar⟩, ?_⟩
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    have hmem : Ψ x uStar ∈ (fun u ↦ Ψ x u) '' S := ⟨uStar, huStar, rfl⟩
    have hbdd : BddAbove ((fun u ↦ Ψ x u) '' S) :=
      (hS_compact.image_of_continuousOn (hcont_u x hx)).bddAbove
    exact le_trans (hsaddle x hx uStar huStar) (le_csSup hbdd hmem)
  have hlower_greatest :
      IsGreatest ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S) (Ψ xStar uStar) := by
    refine ⟨⟨uStar, huStar, hlower_uStar⟩, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, rfl⟩
    have hmem : Ψ xStar u ∈ (fun x ↦ Ψ x u) '' P := ⟨xStar, hxStar, rfl⟩
    have hbdd : BddBelow ((fun x ↦ Ψ x u) '' P) :=
      (hP_compact.image_of_continuousOn (hcont_x u hu)).bddBelow
    exact le_trans (csInf_le hbdd hmem) (hsaddle xStar hxStar u hu)
  calc
    sInf ((fun x ↦ sSup ((fun u ↦ Ψ x u) '' S)) '' P) = Ψ xStar uStar := hupper_least.csInf_eq
    _ = sSup ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S) := hlower_greatest.csSup_eq.symm

/-- A continuous real payoff, concave in its first argument and convex in its second,
has an extended-real saddle point on the constrained subtypes. -/
theorem exists_subtype_saddlePoint_of_continuousOn
    {C : Set U} {D : Set X} (hC : C.Nonempty) (hD : D.Nonempty)
    (hcC : IsCompact C) (hcD : IsCompact D) {J : U → X → ℝ}
    (hJ : ContinuousOn (fun p : U × X => J p.1 p.2) (C ×ˢ D))
    (hconc : ∀ v ∈ D, ConcaveOn ℝ C (fun u => J u v))
    (hconv : ∀ u ∈ C, ConvexOn ℝ D (J u)) :
    ∃ u : C, ∃ v : D, IsSaddlePoint (fun x : C => fun y : D => (J x y : EReal)) u v := by
  have hswap : ContinuousOn (fun p : X × U => J p.2 p.1) (D ×ˢ C) :=
    hJ.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  obtain ⟨v, hv, u, hu, hs⟩ :=
    exists_saddlePointOn_of_continuousOn (Ψ := fun y x => J x y)
      hD hC hcD hcC hswap hconv hconc
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, ?_⟩
  · intro x
    exact EReal.coe_le_coe_iff.mpr (hs v hv x x.property)
  · intro y
    exact EReal.coe_le_coe_iff.mpr (hs y y.property u hu)

end Sion

variable {Q : Type u}

/-- A minimax linearization parameter for `f₁, f₂ : Q → ℝ` is a scalar
`lam ∈ [0, 1]` such that the extended-real infimum of the pointwise maximum
`x ↦ max (f₁ x) (f₂ x)` equals the extended-real infimum of the affine combination
`x ↦ lam * f₁ x + (1 - lam) * f₂ x`. -/
@[expose] def IsMinimaxLinearizationParameter
    (f₁ f₂ : Q → ℝ) (lam : unitInterval) : Prop :=
  sInf (Set.range fun x ↦ ((max (f₁ x) (f₂ x) : ℝ) : EReal)) =
    sInf (Set.range fun x ↦ ((AffineMap.lineMap (f₂ x) (f₁ x) (lam : ℝ) : ℝ) : EReal))

/-- A weight is a minimax linearization parameter exactly when the extended-real infimum of
the pointwise maximum equals that of the weighted affine combination. -/
@[simp] theorem isMinimaxLinearizationParameter_iff
    (f₁ f₂ : Q → ℝ) (lam : unitInterval) :
    IsMinimaxLinearizationParameter f₁ f₂ lam ↔
      sInf (Set.range fun x ↦ ((max (f₁ x) (f₂ x) : ℝ) : EReal)) =
        sInf (Set.range fun x ↦ ((AffineMap.lineMap (f₂ x) (f₁ x) (lam : ℝ) : ℝ) : EReal)) :=
  Iff.rfl
