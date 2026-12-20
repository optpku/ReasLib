/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.LinearImage
public import ReasLib.Analysis.Convex.Conjugate.DomainSeparation
public import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
import ReasLib.Analysis.Convex.RecessionFunction.LinearImage
import ReasLib.Analysis.Convex.EpigraphHull.Recession

/-!
# Fenchel conjugates of linear pullbacks

When the range of a linear map meets the relative interior of a convex
function's effective domain, the conjugate of its pullback is the infimum of
the original conjugate over each adjoint fiber. Every infimum below positive
infinity is attained. For proper convex functions the fiber infimum is closed,
and closure commutes with pullback under the same qualification.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

/-- A negative-infinite value forces every conjugate value to be positive infinity. -/
theorem conjugate_eq_top_of_eq_bot {n : ℕ} {g : (Fin n → ℝ) → EReal}
    {x : Fin n → ℝ} (hx : g x = ⊥) : fenchelConjugate g = ⊤ := by
  funext p
  apply top_unique
  rw [fenchelConjugate_eq_iSup]
  exact le_iSup_of_le x (by simp [hx])

/-- Under relative-interior feasibility an improper convex function and its pullback
both have identically infinite conjugates. -/
theorem conjugate_comp_eq_top_of_improper {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hg : ConvexFunction g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g))
    (hproper : ¬ ProperConvexFunctionOn Set.univ g) :
    fenchelConjugate (fun x => g (WithLp.ofLp (A (WithLp.toLp 2 x)))) = ⊤ ∧
      fenchelConjugate g = ⊤ := by
  obtain ⟨x, hx⟩ := hri
  have hb := improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain
    (f := g) ⟨hg, hproper⟩ (x := A x) hx
  exact ⟨conjugate_eq_top_of_eq_bot (x := WithLp.ofLp x) hb, conjugate_eq_top_of_eq_bot hb⟩

/-- Closure commutes with Euclidean linear pullback when the range meets the
relative interior of the proper convex function's effective domain. -/
theorem closure_comp_of_mem_ri {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {g : (Fin m → ℝ) → EReal} (hgproper : ProperConvexFunctionOn Set.univ g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g)) :
    convexFunctionClosure (fun x => g (WithLp.ofLp (A (WithLp.toLp 2 x)))) =
      fun x => convexFunctionClosure g (WithLp.ofLp (A (WithLp.toLp 2 x))) := by
  let B := (EuclideanSpace.coordLinearMap A).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
  apply convexFunctionClosure_precomp_linearMap_eq hgproper B
  obtain ⟨x, hx⟩ := hri
  refine ⟨WithLp.ofLp x, ?_⟩
  rw [ContinuousLinearEquiv.image_symm_eq_preimage]
  exact hx

/-- The fiber infimum of the conjugate along the adjoint is closed, and every
value below positive infinity is attained, under relative-interior feasibility. -/
theorem adjointImage_closed_and_attained {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hgproper : ProperConvexFunctionOn Set.univ g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g)) :
    let h := fun p : Fin n → ℝ => fiberInfimum A.adjoint
      (fun y => fenchelConjugate g (WithLp.ofLp y)) (WithLp.toLp 2 p)
    convexFunctionClosure h = h ∧ ∀ p, h p = ⊤ ∨
      ∃ y, A.adjoint y = WithLp.toLp 2 p ∧ fenchelConjugate g (WithLp.ofLp y) = h p := by
  let B := (EuclideanSpace.coordLinearMap A.adjoint).comp
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap
  let f := fenchelConjugate g
  let r := recessionFunctionEReal f
  have hf := proper_fenchelConjugate_of_proper m hgproper
  have hc := fenchelConjugate_closedConvex m g
  have hs : SupportFunction.coordinate (effectiveDomain Set.univ g) = r := by
    simpa only [effectiveDomain_univ_eq_effective_domain] using support_domain_eq_recession_conjugate g hgproper
  have hp := SupportFunction.coordinate_closedProperConvex_posHom _
    (properConvexFunctionOn_effectiveDomain_nonempty hgproper) (effectiveDomain_convex hgproper.1)
  have hrec := rayRecessionCone_epigraph_eq_epigraph_k (f := fun _ : Fin 1 => f)
    (k := r) (fun _ => convex_epigraph_of_convexFunctionOn hf.1) (fun _ => hf)
    (fun _ => recessionFunctionEReal_eq_sSup_unrestricted f) 0
  have hk := (no_adjoint_recession_obstruction_iff A g hgproper).2 hri
  have him := B.infimalImage_closed_proper_recession (h := f) (h0_plus := r)
    ⟨hc.2, hc.1⟩ hf hrec (hs ▸ hp.2.2) (hs ▸ hp.2.1) (by
      intro z hz hn he
      exact hk ⟨WithLp.toLp 2 z, congrArg (WithLp.toLp 2) he, hz, hn⟩)
  have hval (p : Fin n → ℝ) :
      imageUnderLinearMap B f p = fiberInfimum A.adjoint
        (fun y => f (WithLp.ofLp y)) (WithLp.toLp 2 p) := by
    rw [imageUnderLinearMap_eq_fiberInfimum, fiberInfimum_apply, fiberInfimum_apply]
    congr 1
    ext t
    exact ⟨fun ⟨x, hx, ht⟩ => ⟨WithLp.toLp 2 x, congrArg (WithLp.toLp 2) hx, ht⟩,
      fun ⟨x, hx, ht⟩ => ⟨WithLp.ofLp x, congrArg WithLp.ofLp hx, ht⟩⟩
  let H := fun p : Fin n → ℝ => fiberInfimum A.adjoint (fun y => f (WithLp.ofLp y)) (WithLp.toLp 2 p)
  change convexFunctionClosure H = H ∧ ∀ p, H p = ⊤ ∨ ∃ y, A.adjoint y = WithLp.toLp 2 p ∧ f _ = H p
  rw [show H = imageUnderLinearMap B f from (funext hval).symm]
  refine ⟨convexFunctionClosure_eq_of_closedConvexFunction him.1
    (fun x => him.2.1.2.2 x (Set.mem_univ x)), ?_⟩
  intro p
  by_cases h : imageUnderLinearMap B f p = ⊤
  · exact Or.inl h
  · obtain ⟨x, hx, hv⟩ := him.2.2.2 p h
    exact Or.inr ⟨WithLp.toLp 2 x, congrArg (WithLp.toLp 2) hx, hv.symm⟩

/-- For a proper convex function, relative-interior feasibility gives the exact
adjoint fiber formula for its pullback conjugate, with attainment below infinity. -/
theorem conjugate_comp_of_proper_of_mem_ri {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hgproper : ProperConvexFunctionOn Set.univ g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g)) :
    let h := fun p : Fin n → ℝ => fiberInfimum A.adjoint
      (fun y => fenchelConjugate g (WithLp.ofLp y)) (WithLp.toLp 2 p)
    fenchelConjugate (fun x ↦ g (WithLp.ofLp (A (WithLp.toLp 2 x)))) = h ∧ ∀ p, h p = ⊤ ∨
      ∃ y, A.adjoint y = WithLp.toLp 2 p ∧ fenchelConjugate g (WithLp.ofLp y) = h p := by
  obtain ⟨hclosed, hatt⟩ := adjointImage_closed_and_attained A g hgproper hri
  refine ⟨?_, hatt⟩
  rw [← fenchelConjugate_eq_of_convexFunctionClosure n, closure_comp_of_mem_ri A hgproper hri]
  exact (conjugate_closure_comp_eq_adjointImage_closure A g hgproper.1).trans hclosed

/-- The conjugate of a convex pullback is the attained adjoint image when the
range meets the relative interior of the domain, including the improper case. -/
theorem conjugate_comp_of_mem_ri {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) (hg : ConvexFunction g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m
      (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g)) :
    let h := fun p : Fin n → ℝ => fiberInfimum A.adjoint
      (fun y => fenchelConjugate g (WithLp.ofLp y)) (WithLp.toLp 2 p)
    fenchelConjugate (fun x ↦ g (WithLp.ofLp (A (WithLp.toLp 2 x)))) = h ∧ ∀ p, h p = ⊤ ∨
      ∃ y, A.adjoint y = WithLp.toLp 2 p ∧ fenchelConjugate g (WithLp.ofLp y) = h p := by
  by_cases hp : ProperConvexFunctionOn Set.univ g
  · exact conjugate_comp_of_proper_of_mem_ri A g hp hri
  · obtain ⟨hpull, hstar⟩ := conjugate_comp_eq_top_of_improper A g hg hri hp
    dsimp only
    rw [hpull, hstar]
    have hv (p : Fin n → ℝ) : fiberInfimum A.adjoint (fun _ ↦ (⊤ : EReal)) (WithLp.toLp 2 p) = ⊤ := by
      simp [fiberInfimum]
    exact ⟨funext (fun p ↦ (hv p).symm), fun p ↦ Or.inl (hv p)⟩

/-- If the range of a coordinate linear map meets the relative interior of the effective
domain of a convex function, the conjugate of the pullback is the infimum of the conjugate
over coordinate adjoint fibers. Every such infimum below positive infinity is attained. -/
theorem conjugate_comp_coordinate_attained {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (g : (Fin m → ℝ) → EReal)
    (hg : ConvexFunction g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ g)) :
    fenchelConjugate (fun x => g (A x)) = imageUnderLinearMap A.coordinateAdjoint (fenchelConjugate g) ∧
      ∀ p, imageUnderLinearMap A.coordinateAdjoint (fenchelConjugate g) p < ⊤ →
        ∃ q, A.coordinateAdjoint q = p ∧
          fenchelConjugate g q = imageUnderLinearMap A.coordinateAdjoint (fenchelConjugate g) p := by
  let e := WithLp.linearEquiv (2 : ENNReal) ℝ (Fin n → ℝ)
  let f := WithLp.linearEquiv (2 : ENNReal) ℝ (Fin m → ℝ)
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    f.symm.toLinearMap.comp (A.comp e.toLinearMap)
  have hriB : ∃ x, B x ∈ euclideanRelativeInterior m (WithLp.ofLp ⁻¹' effectiveDomain Set.univ g) := by
    obtain ⟨x, hx⟩ := hri
    refine ⟨WithLp.toLp 2 x, ?_⟩
    have hx' := mem_euclideanRelativeInterior_fin_iff.mp hx
    rw [ContinuousLinearEquiv.image_symm_eq_preimage] at hx'
    exact hx'
  have hval (p : Fin n → ℝ) :
      imageUnderLinearMap A.coordinateAdjoint (fenchelConjugate g) p =
        fiberInfimum B.adjoint (fun q => fenchelConjugate g (WithLp.ofLp q)) (WithLp.toLp 2 p) := by
    rw [imageUnderLinearMap_eq_fiberInfimum, fiberInfimum_apply, fiberInfimum_apply]
    congr 1
    ext t
    exact ⟨fun ⟨q, hq, ht⟩ => ⟨WithLp.toLp 2 q, congrArg (WithLp.toLp 2) hq, ht⟩,
      fun ⟨q, hq, ht⟩ => ⟨WithLp.ofLp q, congrArg WithLp.ofLp hq, ht⟩⟩
  obtain ⟨heq, hatt⟩ := conjugate_comp_of_mem_ri B g hg hriB
  refine ⟨heq.trans (funext hval).symm, ?_⟩
  intro p hp
  rw [hval] at hp ⊢
  rcases hatt p with htop | ⟨q, hq, hv⟩
  · exact (hp.ne htop).elim
  · exact ⟨WithLp.ofLp q, congrArg WithLp.ofLp hq, hv⟩

/-- The Fenchel conjugate of a convex linear pullback is the image of the original
conjugate under the coordinate adjoint, provided the range meets the relative interior
of the original effective domain. -/
theorem conjugate_comp_eq_coordinateAdjoint_image {n m : ℕ}
    (g : (Fin m → ℝ) → EReal) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hg : ConvexFunction g)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ g)) :
    fenchelConjugate (fun x => g (A x)) = imageUnderLinearMap A.coordinateAdjoint (fenchelConjugate g) :=
  (conjugate_comp_coordinate_attained A g hg hri).1

end ERealConvex
