/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Coordinate
public import ReasLib.Analysis.Convex.Conjugate.Cofinite
public import ReasLib.Analysis.Convex.Legendre.Duality
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative

/-!
# Legendre conjugacy on the whole Euclidean space

The gradient of an everywhere differentiable convex function is bijective
exactly when the function is strictly convex and its Fenchel conjugate is
finite everywhere. Under bijectivity, the conjugate is differentiable,
strictly convex and co-finite. Its gradient is the inverse of the original
gradient, under the Euclidean coordinate identification.

The real conjugate is evaluated by subtracting the primal value from the
duality pairing at the inverse-gradient point. Its extended-real lift
agrees with the Fenchel conjugate, and applying the Legendre construction
again recovers the primal function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

public section

open Set

namespace ReasLib

/-- The inverse-gradient Legendre conjugate candidate evaluates the dual pairing
minus the primal value at the preimage selected by `Function.invFun`. -/
@[expose] noncomputable def gradientLegendreConjugate {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun xStar =>
    let x := Function.invFun (gradient f) xStar
    dotProduct (fun i => x i) (fun i => xStar i) - f x

private theorem coordinateGradient_transport {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Differentiable ℝ f) (x : Fin n → ℝ) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    euclideanGradientAt (fun y => f (e.symm y)) x = e (gradient f (e.symm x)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hd := hf.comp e.symm.differentiable
  have hfun : (fun z => f (e.symm (e z))) = f := by
    funext z
    rw [e.symm_apply_apply]
  have h := euclideanGradientAt_eq_coords_gradient (f := f ∘ e.symm) (x := x)
    hd.differentiableAt
  change e (gradient (fun z => f (e.symm (e z))) (e.symm x)) = _ at h
  rw [hfun] at h
  exact h.symm

private theorem coordinateLift_interior {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    interior (effectiveDomain Set.univ (fun x => (f x : EReal))) = Set.univ := by
  have hd : effectiveDomain Set.univ (fun x => (f x : EReal)) = Set.univ := by
    ext x
    simp [effectiveDomain_eq]
  rw [hd, interior_univ]

private theorem coordinateLift_jensen {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : IsJensenProperConvex (fun x => (f x : EReal)) := by
  refine ⟨⟨fun x => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_⟩
  intro x y a b ha hb hab
  simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, smul_eq_mul] using
    hf.2 (mem_univ x) (mem_univ y) ha hb hab

/-- For a differentiable convex function on the whole Euclidean space, gradient
injectivity is equivalent to uniqueness in both directions of the graph of
supporting slopes of its extended-real coordinate lift. -/
theorem gradient_injective_iff_biUnique_subgradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ Set.univ f) (hf_differentiable : Differentiable ℝ f) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let F : (Fin n → ℝ) → EReal := fun x => (f (e.symm x) : EReal)
    Function.Injective (gradient f) ↔
      Relator.BiUnique (fun x u => u ∈ subgradientInequalitySet F x) := by
  intro e F
  have hmem {x : Fin n → ℝ} {u : Module.Dual ℝ (Fin n → ℝ)} :
      u ∈ subgradientInequalitySet F x ↔ u = dotProductEquiv ℝ (Fin n) (e (gradient f (e.symm x))) := by
    rw [coordinateLift_subgradient_eq_singleton_gradient f hf_convex hf_differentiable,
      mem_singleton_iff, coordinateGradient_transport f hf_differentiable]
  constructor
  · intro hinj
    refine ⟨?_, ?_⟩
    · intro x y u hx hy
      exact e.symm.injective (hinj (e.injective
        ((dotProductEquiv ℝ (Fin n)).injective ((hmem.mp hx).symm.trans (hmem.mp hy)))))
    · intro x u v hu hv
      exact (hmem.mp hu).trans (hmem.mp hv).symm
  · intro h x y hxy
    apply e.injective
    apply h.1 (hmem.mpr rfl)
    exact hmem.mpr (by simp [e.symm_apply_apply, hxy])

/-- Strict convexity on the whole space is invariant under the Euclidean coordinate equivalence. -/
private theorem strictConvexOn_univ_iff_coordinates
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    StrictConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f ↔
      StrictConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) fFin := by
  intro fFin
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · intro hStrict
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hxy' : e.symm x ≠ e.symm y := by
      intro hEq
      apply hxy
      exact e.symm.injective hEq
    -- Transport the strict inequality through the linear coordinate equivalence.
    have hcore :=
      hStrict.2 (x := e.symm x) (by simp) (y := e.symm y) (by simp) hxy' ha hb hab
    simpa only [fFin, ← e.symm.map_smul, ← e.symm.map_add, e.symm_apply_apply,
      e.apply_symm_apply, e.map_smul, e.map_add] using hcore
  · intro hStrict
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hxy' : e x ≠ e y := by
      intro hEq
      apply hxy
      exact e.injective hEq
    -- Pull the coordinate inequality back along the inverse equivalence.
    have hcore :=
      hStrict.2 (x := e x) (by simp) (y := e y) (by simp) hxy' ha hb hab
    change f (e.symm (a • e x + b • e y)) <
      a • f (e.symm (e x)) + b • f (e.symm (e y)) at hcore
    simpa only [map_add, map_smul, e.symm_apply_apply] using hcore

/-- A right inverse of the coordinate gradient of a differentiable function with
bijective gradient is the transported inverse of its Euclidean gradient. -/
theorem dualSelector_eq_coords_inv_gradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_differentiable : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f))
    (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hselector : ∀ xStar : Fin n → ℝ,
      let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
      euclideanGradientAt fFin (g xStar) = xStar) :
    ∀ xStar : Fin n → ℝ,
      g xStar =
        (EuclideanSpace.equiv (Fin n) ℝ)
          (Function.invFun (gradient f) ((EuclideanSpace.equiv (Fin n) ℝ).symm xStar)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let fFin : (Fin n → ℝ) → ℝ := fun x => f (e.symm x)
  intro xStar
  have hselector' : euclideanGradientAt fFin (g xStar) = xStar := by
    simpa [fFin, e, Function.comp_def] using hselector xStar
  have hgradAtSelector :
      gradient f (e.symm (g xStar)) = e.symm xStar := by
    apply e.injective
    -- The transport lemma rewrites the Euclidean gradient equality back in source coordinates.
    calc
      e (gradient f (e.symm (g xStar))) = euclideanGradientAt fFin (g xStar) := by
        exact (coordinateGradient_transport f hf_differentiable (g xStar)).symm
      _ = xStar := hselector'
      _ = e (e.symm xStar) := by simp
  have hpreimageEq :
      e.symm (g xStar) =
        Function.invFun (gradient f) (e.symm xStar) := by
    apply hbij.1
    calc
      gradient f (e.symm (g xStar)) = e.symm xStar := hgradAtSelector
      _ = gradient f (Function.invFun (gradient f) (e.symm xStar)) := by
        symm
        exact Function.rightInverse_invFun hbij.2 (e.symm xStar)
  -- Apply the coordinate equivalence again to return to the `Fin n → ℝ` presentation.
  have heq := congrArg e hpreimageEq
  rw [e.apply_symm_apply] at heq
  exact heq

/-- The image of an injective gradient of a differentiable convex function,
in real coordinates, is the interior of the effective domain of the lift's
Fenchel conjugate. -/
theorem coordinateGradient_image_eq_interior_conjDomain
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ Set.univ f) (hf_differentiable : Differentiable ℝ f)
    (hInjective : Function.Injective (gradient f)) :
    let fFin := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    let F := fun x => (fFin x : EReal)
    euclideanGradientAt fFin '' Set.univ =
      interior (effectiveDomain Set.univ (ERealConvex.fenchelConjugate F)) := by
  intro fFin F
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hc : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, e, Function.comp_def] using hf_convex.comp_linearMap e.symm.toLinearMap
  have hj : IsJensenProperConvex F := coordinateLift_jensen hc
  have hlsc : LowerSemicontinuous F := hf_convex.closedConvexFunction_coe_comp_toLp.2
  have hleg := (biUnique_subgradient_iff_legendreTypeOn_interior F hj hlsc).mp
    ((gradient_injective_iff_biUnique_subgradient f hf_convex hf_differentiable).mp hInjective)
  obtain ⟨L, htarget, _, _, _, _, grad, _, hLfun, _, _, huniq, _⟩ :=
    (legendreTypeOn_interior_iff_fenchelConjugate F hj hlsc).2 hleg
  have hC : interior (effectiveDomain Set.univ F) = Set.univ := coordinateLift_interior fFin
  have hgrad : grad = euclideanGradientAt fFin := by
    funext x
    symm
    apply huniq (by rw [hC]; exact mem_univ x)
    rw [coordinateLift_subgradient_eq_singleton_gradient f hf_convex hf_differentiable]
    exact mem_singleton _
  rw [← htarget, L.image_eq, hLfun, hgrad, hC]

/-- The gradient of a differentiable convex function on the whole Euclidean
space is bijective exactly when the function is strictly convex and its
extended-real coordinate lift is co-finite. -/
theorem gradient_bijective_iff_strictConvex_and_cofinite
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ Set.univ f) (hf_differentiable : Differentiable ℝ f) :
    let fFin := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    Function.Bijective (gradient f) ↔
      StrictConvexOn ℝ Set.univ f ∧ ERealConvex.IsCofinite (fun x => (fFin x : EReal)) := by
  intro fFin
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let F : (Fin n → ℝ) → EReal := fun x => (fFin x : EReal)
  have hc : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, e, Function.comp_def] using hf_convex.comp_linearMap e.symm.toLinearMap
  have hj : IsJensenProperConvex F := coordinateLift_jensen hc
  have hlsc : LowerSemicontinuous F := hf_convex.closedConvexFunction_coe_comp_toLp.2
  have hC : interior (effectiveDomain Set.univ F) = Set.univ := coordinateLift_interior fFin
  have hsmooth : IsEssentiallySmooth F := by
    apply (subgradient_rightUnique_iff_essentiallySmooth F hj hlsc).mp
    intro x u v hu hv
    rw [coordinateLift_subgradient_eq_singleton_gradient f hf_convex hf_differentiable, mem_singleton_iff] at hu hv
    exact hu.trans hv.symm
  have hstrict : Function.Injective (gradient f) ↔ StrictConvexOn ℝ Set.univ f := by
    have hi := gradient_injective_iff_biUnique_subgradient f hf_convex hf_differentiable
    have hl := biUnique_subgradient_iff_legendreTypeOn_interior F hj hlsc
    have hs := legendreTypeOn_interior_iff F hj
    dsimp only at hi hl hs
    rw [hC] at hl
    rw [hC, and_iff_left hsmooth] at hs
    have ht : StrictConvexOn ℝ Set.univ fFin ↔ StrictConvexOn ℝ Set.univ f :=
      (strictConvexOn_univ_iff_coordinates f).symm
    exact hi.trans (hl.trans (hs.trans (by
      simpa only [F, EReal.toReal_coe] using ht)))
  have hsurj : Function.Surjective (gradient f) ↔ Function.Surjective (euclideanGradientAt fFin) := by
    constructor
    · intro h y
      obtain ⟨z, hz⟩ := h (e.symm y)
      refine ⟨e z, ?_⟩
      rw [coordinateGradient_transport f hf_differentiable, e.symm_apply_apply, hz, e.apply_symm_apply]
    · intro h z
      obtain ⟨x, hx⟩ := h (e z)
      refine ⟨e.symm x, e.injective ?_⟩
      rwa [← coordinateGradient_transport f hf_differentiable]
  have hfinite := ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite fFin hc
  constructor
  · intro h
    refine ⟨hstrict.mp h.1, hfinite.mpr ⟨?_, ?_⟩⟩
    · have himage := coordinateGradient_image_eq_interior_conjDomain f hf_convex hf_differentiable h.1
      change euclideanGradientAt fFin '' Set.univ =
        interior (effectiveDomain Set.univ (ERealConvex.fenchelConjugate F)) at himage
      rw [image_univ, range_eq_univ.mpr (hsurj.mp h.2)] at himage
      apply eq_univ_of_univ_subset
      intro x hx
      exact interior_subset (himage ▸ hx)
    · intro y
      exact (proper_fenchelConjugate_of_proper n
        (properConvexFunctionOn_univ_of_jensen F hj)).2.2 y (mem_univ y)
  · rintro ⟨hs, hcof⟩
    have hi := hstrict.mpr hs
    refine ⟨hi, hsurj.mpr (range_eq_univ.mp ?_)⟩
    have himage := coordinateGradient_image_eq_interior_conjDomain f hf_convex hf_differentiable hi
    change euclideanGradientAt fFin '' Set.univ =
      interior (effectiveDomain Set.univ (ERealConvex.fenchelConjugate F)) at himage
    rwa [image_univ, (hfinite.mp hcof).1, interior_univ] at himage

/-- A differentiable convex function with bijective gradient gives primal and
dual Legendre conjugate packages on the whole space. The primal selection is
the coordinate gradient, and the dual selection is its two-sided inverse. -/
theorem exists_legendrePackages_of_bijective_gradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f)) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    let F : (Fin n → ℝ) → EReal := fun x => (fFin x : EReal)
    ∃ L :
        LegendreConjugatePackageOn (fun x xStar : Fin n → ℝ => dotProduct x xStar)
          (interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) F)) F,
      L.target = Set.univ ∧
      Set.EqOn L.conjFun (ERealConvex.fenchelConjugate F) Set.univ ∧
      ∃ LStar :
          LegendreConjugatePackageOn (fun xStar x : Fin n → ℝ => dotProduct x xStar)
            (interior
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate F)))
            (ERealConvex.fenchelConjugate F),
        LStar.target = Set.univ ∧
        Set.EqOn LStar.conjFun F Set.univ ∧
        ∃ gradStar : (Fin n → ℝ) → (Fin n → ℝ),
          L.toFun = euclideanGradientAt fFin ∧
          LStar.toFun = gradStar ∧
          (∀ xStar : Fin n → ℝ, euclideanGradientAt fFin (gradStar xStar) = xStar) ∧
          (∀ x : Fin n → ℝ, gradStar (euclideanGradientAt fFin x) = x) := by
  intro fFin F
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let C := interior (effectiveDomain Set.univ F)
  let CStar := interior (effectiveDomain Set.univ (ERealConvex.fenchelConjugate F))
  have hc : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, e, Function.comp_def] using hf_convex.comp_linearMap e.symm.toLinearMap
  have hj : IsJensenProperConvex F := coordinateLift_jensen hc
  have hlsc : LowerSemicontinuous F := hf_convex.closedConvexFunction_coe_comp_toLp.2
  have hC : C = Set.univ := coordinateLift_interior fFin
  have hCStar : CStar = Set.univ := by
    have hcof := ((gradient_bijective_iff_strictConvex_and_cofinite f hf_convex hf_differentiable).mp hbij).2
    simpa [CStar, F] using congrArg interior
      ((ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite fFin hc).mp hcof).1
  have hleg := (biUnique_subgradient_iff_legendreTypeOn_interior F hj hlsc).mp
    ((gradient_injective_iff_biUnique_subgradient f hf_convex hf_differentiable).mp hbij.1)
  obtain ⟨L, htarget, hconj, LStar, htargetStar, hconjStar, grad, gradStar,
    hLfun, hLStarFun, _, huniq, _, _, h, hmap, hmapStar⟩ :=
    (legendreTypeOn_interior_iff_fenchelConjugate F hj hlsc).2 hleg
  have hgrad : grad = euclideanGradientAt fFin := by
    funext x
    symm
    apply huniq (by change x ∈ C; rw [hC]; exact mem_univ x)
    rw [coordinateLift_subgradient_eq_singleton_gradient f hf_convex hf_differentiable]
    exact mem_singleton _
  have hall (x : Fin n → ℝ) : x ∈ C := by rw [hC]; exact mem_univ x
  have hallStar (y : Fin n → ℝ) : y ∈ CStar := by rw [hCStar]; exact mem_univ y
  refine ⟨L, htarget.trans hCStar, ?_, LStar, htargetStar.trans hC, ?_, gradStar,
    hLfun.trans hgrad, hLStarFun, ?_, ?_⟩
  · exact fun y _ => hconj (hallStar y)
  · exact fun x _ => hconjStar (hall x)
  · intro y
    let u : CStar := ⟨y, hallStar y⟩
    have hy := congrArg Subtype.val (h.apply_symm_apply u)
    rw [hmap, hmapStar, hgrad] at hy
    exact hy
  · intro x
    let u : C := ⟨x, hall x⟩
    have hx := congrArg Subtype.val (h.symm_apply_apply u)
    rw [hmapStar, hmap, hgrad] at hx
    exact hx

private theorem finiteConjugate_gradient_data
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f)) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let fFin := fun x => f (e.symm x)
    let F := fun x => (fFin x : EReal)
    let G := ERealConvex.fenchelConjugate F
    let g := fun y => (G y).toReal
    Differentiable ℝ g ∧ StrictConvexOn ℝ Set.univ g ∧
      ERealConvex.IsCofinite (fun y => (g y : EReal)) ∧
      (fun y => (g y : EReal)) = G ∧
      ∀ y, euclideanGradientAt fFin (euclideanGradientAt g y) = y := by
  intro e fFin F G g
  have hcFin : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, Function.comp_def] using hc.comp_linearMap e.symm.toLinearMap
  have hj : IsJensenProperConvex F := coordinateLift_jensen hcFin
  have hp := properConvexFunctionOn_univ_of_jensen F hj
  have hclosed : ERealFunction.ClosedConvexFunction F := hc.closedConvexFunction_coe_comp_toLp
  have hpG : ProperConvexFunctionOn Set.univ G := proper_fenchelConjugate_of_proper n hp
  have hbot : ∀ y, G y ≠ ⊥ := fun y => hpG.2.2 y (mem_univ y)
  have hdom : effectiveDomain Set.univ G = Set.univ :=
    ((ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite fFin hcFin).mp
      ((gradient_bijective_iff_strictConvex_and_cofinite f hc hd).mp hbij).2).1
  have hLift : (fun y => (g y : EReal)) = G :=
    ERealConvex.coe_toReal_fenchelConjugate F hdom hpG
  have hfinite : finite_domain G = Set.univ := by
    rwa [finite_domain_eq_effective_domain hbot, ← effectiveDomain_univ_eq_effective_domain]
  have hdomNonempty : (effective_domain G).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain, hdom]
    exact ⟨0, mem_univ _⟩
  have hleg := (biUnique_subgradient_iff_legendreTypeOn_interior F hj hclosed.2).mp
    ((gradient_injective_iff_biUnique_subgradient f hc hd).mp hbij.1)
  have hdual := legendreTypeOn_interior_iff_fenchelConjugate F hj hclosed.2
  have hlegG := hdual.1.mp hleg
  have hstrict : StrictConvexOn ℝ Set.univ g := by
    change IsLegendreTypeOn (interior (effectiveDomain Set.univ G)) G at hlegG
    rw [hdom, interior_univ] at hlegG
    exact hlegG.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, selector, _, _, _, _, hmem, huniq, _⟩ := hdual.2 hleg
  have hcG := (convexFunctionOn_univ_iff_is_convex_function G).mp hpG.1
  have hgrad (y : Fin n → ℝ) :
      DifferentiableAt ℝ g y ∧ euclideanGradientAt g y = selector y := by
    have hy : y ∈ interior (effectiveDomain Set.univ G) := by rw [hdom, interior_univ]; trivial
    have hyFin : y ∈ interior (finite_domain G) := by rw [hfinite, interior_univ]; trivial
    let D := ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap)
    have hD (z : Fin n → ℝ) :
        D z ∈ strongDualSubdifferential G y ↔
          dotProductEquiv ℝ (Fin n) z ∈ subgradientInequalitySet G y := by
      rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hdomNonempty]
      rfl
    have hsingle : (strongDualSubdifferential G y).Subsingleton := by
      intro a ha b hb
      obtain ⟨a, rfl⟩ := D.surjective a
      obtain ⟨b, rfl⟩ := D.surjective b
      exact congrArg D ((huniq hy ((hD a).mp ha)).trans (huniq hy ((hD b).mp hb)).symm)
    -- The coordinate space uses the product norm, so apply the singleton criterion
    -- in its normed-space form to obtain the Fréchet derivative itself.
    obtain ⟨l, hl, hdir⟩ :=
      exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton G y hcG hyFin hsingle
    have hderiv : HasFDerivAt g l y :=
      hasFDerivAt_toReal_of_directionalDerivativeEq_apply G y hcG hyFin hdir
    have heq : l = D (selector y) := hsingle hl ((hD _).mpr (hmem y hy))
    refine ⟨hderiv.differentiableAt, (dotProductEquiv ℝ (Fin n)).injective ?_⟩
    apply LinearMap.ext
    intro v
    change dotProduct (euclideanGradientAt g y) v = dotProduct (selector y) v
    rw [← fderiv_apply_eq_dot_euclideanGradientAt, hderiv.fderiv, heq]
    rfl
  have hbiconj : ERealConvex.fenchelConjugate G = F :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n F hclosed.2 hclosed.1
      (fun x => hp.2.2 x (mem_univ x))
  have hcof : ERealConvex.IsCofinite (fun y => (g y : EReal)) := by
    apply (ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite g hstrict.convexOn).mpr
    rw [hLift, hbiconj]
    exact ⟨by ext x; simp [effectiveDomain_eq, F], fun x => EReal.coe_ne_bot _⟩
  refine ⟨fun y => (hgrad y).1, hstrict, hcof, hLift, ?_⟩
  intro y
  have hy : y ∈ interior (effectiveDomain Set.univ G) := by rw [hdom, interior_univ]; trivial
  have hs := (ERealConvex.mem_subgradient_iff_mem_conjugate_subgradient F hclosed hp
    (selector y) y).mpr (hmem y hy)
  rw [coordinateLift_subgradient_eq_singleton_gradient f hc hd, mem_singleton_iff] at hs
  rw [(hgrad y).2, ← (dotProductEquiv ℝ (Fin n)).injective hs]

/-- For a differentiable convex Euclidean function with bijective gradient, the real branch
of the Fenchel conjugate of its coordinate lift is differentiable, strictly convex and
co-finite. Its extended-real lift recovers the full Fenchel conjugate. -/
theorem fenchelConjugate_toReal_properties_of_bijective_gradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f)) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let F := fun x => (f (e.symm x) : EReal)
    let G := ERealConvex.fenchelConjugate F
    let g := fun y => (G y).toReal
    Differentiable ℝ g ∧ StrictConvexOn ℝ Set.univ g ∧
      ERealConvex.IsCofinite (fun y => (g y : EReal)) ∧ (fun y => (g y : EReal)) = G := by
  obtain ⟨hdg, hstrict, hcof, hlift, _⟩ := finiteConjugate_gradient_data f hc hd hbij
  exact ⟨hdg, hstrict, hcof, hlift⟩

/-- For a differentiable convex Euclidean function with bijective gradient, the coordinate
gradient of the real Fenchel conjugate equals any right inverse of the primal coordinate
gradient. -/
theorem euclideanGradientAt_fenchelConjugate_toReal_eq
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f))
    (gradStar : (Fin n → ℝ) → (Fin n → ℝ))
    (hRightInv :
      ∀ xStar : Fin n → ℝ,
        let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
        euclideanGradientAt fFin (gradStar xStar) = xStar) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    let F : (Fin n → ℝ) → EReal := fun x => (fFin x : EReal)
    let fStar : (Fin n → ℝ) → ℝ := fun xStar => (ERealConvex.fenchelConjugate F xStar).toReal
    ∀ xStar : Fin n → ℝ, euclideanGradientAt fStar xStar = gradStar xStar := by
  intro fFin F fStar xStar
  have hgrad := (finiteConjugate_gradient_data f hf_convex hf_differentiable hbij).2.2.2.2
  exact (dualSelector_eq_coords_inv_gradient f hf_differentiable hbij
    (euclideanGradientAt fStar) hgrad xStar).trans
      (dualSelector_eq_coords_inv_gradient f hf_differentiable hbij
        gradStar hRightInv xStar).symm

/-- A differentiable convex Euclidean function with bijective gradient has a differentiable,
strictly convex, co-finite real conjugate on coordinates. This conjugate agrees with the
inverse-gradient value formula, lifts to the Fenchel conjugate, and recovers the original
function when the inverse-gradient formula is applied again. -/
theorem exists_realLegendreConjugate_of_bijective_gradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hbij : Function.Bijective (gradient f)) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    ∃ fStar : (Fin n → ℝ) → ℝ,
      Differentiable ℝ fStar ∧
        StrictConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) fStar ∧
          ERealConvex.IsCofinite (fun x => (fStar x : EReal)) ∧
            (∀ xStar : Fin n → ℝ,
              fStar xStar =
                gradientLegendreConjugate f ((EuclideanSpace.equiv (Fin n) ℝ).symm xStar)) ∧
                  ((fun xStar : Fin n → ℝ => (fStar xStar : EReal)) =
                    ERealConvex.fenchelConjugate (fun x => (fFin x : EReal))) ∧
                    gradientLegendreConjugate
                        (fun xStar : EuclideanSpace ℝ (Fin n) =>
                          fStar ((EuclideanSpace.equiv (Fin n) ℝ) xStar)) =
                      f := by
  intro fFin
  let F : (Fin n → ℝ) → EReal := fun x => (fFin x : EReal)
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let fStar : (Fin n → ℝ) → ℝ := fun y => (ERealConvex.fenchelConjugate F y).toReal
  obtain ⟨hDiffStar, hStrictStar, hCofiniteStar, hLiftEq⟩ :=
    fenchelConjugate_toReal_properties_of_bijective_gradient f hf_convex hf_differentiable hbij
  obtain ⟨L, _, hLconj, _, _, _, gradStar, hLfun, _, hRightInv, _⟩ :=
    exists_legendrePackages_of_bijective_gradient f hf_convex hf_differentiable hbij
  have hSelectorEq :=
    dualSelector_eq_coords_inv_gradient f hf_differentiable hbij gradStar hRightInv
  have hValueFormula :
      ∀ xStar : Fin n → ℝ,
        fStar xStar =
          gradientLegendreConjugate f ((EuclideanSpace.equiv (Fin n) ℝ).symm xStar) := by
    intro xStar
    have hSource : gradStar xStar ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) F) := by
      rw [coordinateLift_interior fFin]; exact mem_univ _
    have hTo :
        L.toFun (gradStar xStar) = xStar := by
      -- The whole-space package says the primal coordinate gradient is the dual selector's inverse.
      calc
        L.toFun (gradStar xStar) = euclideanGradientAt fFin (gradStar xStar) := by
          rw [hLfun]
        _ = xStar := hRightInv xStar
    have hValueEReal :
        ERealConvex.fenchelConjugate F xStar =
          ((((dotProduct (gradStar xStar) xStar : ℝ) : EReal) - F (gradStar xStar))) := by
      -- Evaluate the Legendre value formula at the selector point and rewrite `L.conjFun`.
      calc
        ERealConvex.fenchelConjugate F xStar = L.conjFun xStar := (hLconj (by simp : xStar ∈ Set.univ)).symm
        _ = L.conjFun (L.toFun (gradStar xStar)) := by rw [hTo]
        _ =
            ((((dotProduct (gradStar xStar) (L.toFun (gradStar xStar)) : ℝ) : EReal) -
              F (gradStar xStar))) := L.value_eq hSource
        _ = ((((dotProduct (gradStar xStar) xStar : ℝ) : EReal) - F (gradStar xStar))) := by
              rw [hTo]
    have hFormulaEReal :
        ((fStar xStar : ℝ) : EReal) =
          (((dotProduct (gradStar xStar) xStar - fFin (gradStar xStar) : ℝ) : EReal)) := by
      calc
        ((fStar xStar : ℝ) : EReal) = ERealConvex.fenchelConjugate F xStar := by
          exact congrFun hLiftEq xStar
        _ = ((((dotProduct (gradStar xStar) xStar : ℝ) : EReal) - F (gradStar xStar))) :=
          hValueEReal
        _ = (((dotProduct (gradStar xStar) xStar - fFin (gradStar xStar) : ℝ) : EReal)) := by
          simp [F, EReal.coe_sub]
    -- Convert the `EReal` identity back to a real-valued identity and substitute the selector.
    have hFormulaReal : fStar xStar = dotProduct (gradStar xStar) xStar - fFin (gradStar xStar) := by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal hFormulaEReal
    let x := Function.invFun (gradient f) (e.symm xStar)
    have hs : gradStar xStar = e x := hSelectorEq xStar
    change fStar xStar = dotProduct (e x) xStar - f x
    rw [hs] at hFormulaReal
    change fStar xStar = dotProduct (e x) xStar - f (e.symm (e x)) at hFormulaReal
    rwa [e.symm_apply_apply] at hFormulaReal
  have hDualGradEq :=
    euclideanGradientAt_fenchelConjugate_toReal_eq f hf_convex hf_differentiable hbij gradStar hRightInv
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun xStarE => fStar (e xStarE)
  have hGradGOfGradF :
      ∀ x : EuclideanSpace ℝ (Fin n), gradient g (gradient f x) = x := by
    intro x
    have hDiffAtStar : DifferentiableAt ℝ fStar (e (gradient f x)) :=
      hDiffStar.differentiableAt
    apply e.injective
    -- Transport the dual real gradient back to source coordinates and then substitute the selector.
    calc
      e (gradient g (gradient f x)) = euclideanGradientAt fStar (e (gradient f x)) := by
        simpa [g, e, Function.comp_def] using
          euclideanGradientAt_eq_coords_gradient
            (f := fStar) (x := e (gradient f x)) hDiffAtStar
      _ = gradStar (e (gradient f x)) := hDualGradEq (e (gradient f x))
      _ =
          e
            (Function.invFun (gradient f)
              ((EuclideanSpace.equiv (Fin n) ℝ).symm (e (gradient f x)))) := by
        rw [hSelectorEq (e (gradient f x))]
      _ = e x := by
        have hInvSelf : Function.invFun (gradient f) (gradient f x) = x :=
          Function.leftInverse_invFun hbij.1 x
        simpa [e] using congrArg e hInvSelf
  have hRightInverseGF : Function.RightInverse (gradient f) (gradient g) := by
    intro x
    exact hGradGOfGradF x
  have hLeftInverseFG : Function.LeftInverse (gradient f) (gradient g) := by
    intro y
    rcases hbij.2 y with ⟨x, rfl⟩
    exact congrArg (gradient f) (hGradGOfGradF x)
  have hGradGInjective : Function.Injective (gradient g) :=
    hLeftInverseFG.injective
  have hGradGSurjective : Function.Surjective (gradient g) :=
    hRightInverseGF.surjective
  have hInvGradG :
      ∀ x : EuclideanSpace ℝ (Fin n), Function.invFun (gradient g) x = gradient f x := by
    intro x
    -- Injectivity of `∇ g` identifies the chosen inverse branch with the known preimage `∇ f x`.
    apply hGradGInjective
    calc
      gradient g (Function.invFun (gradient g) x) = x :=
        Function.rightInverse_invFun hGradGSurjective x
      _ = gradient g (gradient f x) := by rw [hGradGOfGradF x]
  refine ⟨fStar, hDiffStar, hStrictStar, hCofiniteStar, hValueFormula, hLiftEq, ?_⟩
  funext x
  -- Evaluate the dual value formula at `∇ f x`, then replace the dual inverse by the known branch.
  rw [gradientLegendreConjugate, hInvGradG x]
  change dotProduct (fun i => gradient f x i) (fun i => x i) - fStar (e (gradient f x)) = f x
  rw [hValueFormula (e (gradient f x))]
  have hdot :
      dotProduct (fun i => gradient f x i) (fun i => x i) =
        dotProduct (fun i => x i) (fun i => gradient f x i) := by
    exact dotProduct_comm _ _
  have hArg :
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (e (gradient f x))) = gradient f x := by
    simp [e]
  have hInvSelf : Function.invFun (gradient f) (gradient f x) = x :=
    Function.leftInverse_invFun hbij.1 x
  rw [gradientLegendreConjugate, hArg, hInvSelf]
  simp [hdot]

/-- The gradient of a differentiable convex Euclidean function is bijective exactly when
the function is strictly convex and its coordinate lift is co-finite. Under bijectivity the
real conjugate is differentiable, strictly convex and co-finite, satisfies the inverse-gradient
formula and Fenchel lift identity, and has the original function as its Legendre conjugate. -/
theorem gradient_bijective_iff_strictConvex_cofinite_and_duality
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    (Function.Bijective (gradient f) ↔
      StrictConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f ∧
        ERealConvex.IsCofinite (fun x => (fFin x : EReal))) ∧
      (Function.Bijective (gradient f) →
        ∃ fStar : (Fin n → ℝ) → ℝ,
          Differentiable ℝ fStar ∧
            StrictConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) fStar ∧
              ERealConvex.IsCofinite (fun x => (fStar x : EReal)) ∧
                (∀ xStar : Fin n → ℝ,
                  fStar xStar =
                    gradientLegendreConjugate f ((EuclideanSpace.equiv (Fin n) ℝ).symm xStar)) ∧
                  ((fun xStar : Fin n → ℝ => (fStar xStar : EReal)) =
                    ERealConvex.fenchelConjugate (fun x => (fFin x : EReal))) ∧
                    gradientLegendreConjugate
                        (fun xStar : EuclideanSpace ℝ (Fin n) =>
                          fStar ((EuclideanSpace.equiv (Fin n) ℝ) xStar)) =
                      f) := by
  exact ⟨gradient_bijective_iff_strictConvex_and_cofinite f hf_convex hf_differentiable,
    exists_realLegendreConjugate_of_bijective_gradient f hf_convex hf_differentiable⟩

end ReasLib
