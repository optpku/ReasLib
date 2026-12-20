/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.FunctionOn
import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.Convex.Function

/-!
# Distance to a convex set

For a nonempty set, distance is the infimal convolution of the norm and
the set's extended indicator, in either order. The distance to a convex
set is convex in a real seminormed space. On a finite real coordinate
space its extended-real lift is also closed and proper. In particular, a
translated coordinate sup norm remains proper and convex and is finite
everywhere.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 2.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 5 and 16.
-/

@[expose] public section

universe u

noncomputable section

section

open Metric

variable {E : Type u} [SeminormedAddCommGroup E]

/-- For a nonempty set `C` in a seminormed additive group, the infimal convolution of its
extended indicator with the norm equals the point-to-set distance as an extended-real value. -/
theorem infimal_convolution_extendedIndicator_norm_eq_infDist
    (C : Set E) (hCne : C.Nonempty) (x : E) :
    (δ_ C □ fun z : E ↦ (‖z‖ : EReal)) x =
      (Metric.infDist x C : EReal) := by
  let F : EReal := (δ_ C □ fun z : E ↦ (‖z‖ : EReal)) x
  have hF_apply : F = ⨅ y : E, (δ_ C) y + (‖x - y‖ : EReal) :=
    infimal_convolution_apply (δ_ C) (fun z : E ↦ (‖z‖ : EReal)) x
  have hF_nonneg : 0 ≤ F := by
    -- Every summand in the defining infimum is nonnegative, so the infimum is nonnegative.
    rw [hF_apply]
    refine le_iInf ?_
    intro y
    by_cases hy : y ∈ C
    · simp [hy]
    · simp [hy]
  have hF_top : F ≠ ⊤ := by
    -- A witness from the nonempty set gives a finite upper bound on the infimum.
    rcases hCne with ⟨y, hy⟩
    have hFy : F ≤ (dist x y : EReal) := by
      rw [hF_apply]
      exact iInf_le_of_le y (by simp [hy, dist_eq_norm])
    intro hF_top
    simp [hF_top] at hFy
  have hF_bot : F ≠ ⊥ := by
    -- A nonnegative extended real value cannot be `⊥`.
    intro hF_bot
    simp [F, hF_bot] at hF_nonneg
  have hF_glb : IsGLB ((fun y : E ↦ dist x y) '' C) F.toReal := by
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases hr with ⟨y, hy, rfl⟩
      have hFy : F ≤ (dist x y : EReal) := by
        rw [hF_apply]
        exact iInf_le_of_le y (by simp [hy, dist_eq_norm])
      exact EReal.toReal_le_toReal hFy hF_bot (by simp)
    · intro z hz
      have hz' : (z : EReal) ≤ F := by
        -- Any lower bound on the distance image is also a lower bound on every summand.
        rw [hF_apply]
        refine le_iInf ?_
        intro y
        by_cases hy : y ∈ C
        · have hyz : z ≤ dist x y := hz ⟨y, hy, rfl⟩
          simpa [hy, dist_eq_norm] using (EReal.coe_le_coe hyz)
        · simp [hy]
      exact EReal.toReal_le_toReal hz' (by simp) hF_top
  have h_toReal : F.toReal = Metric.infDist x C :=
    IsGLB.unique hF_glb (Metric.isGLB_infDist (x := x) (s := C) hCne)
  -- Compare finite extended-real values through their real parts.
  exact (EReal.toReal_eq_toReal hF_top hF_bot (by simp) (by simp)).mp h_toReal

end

section

open Metric

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a convex set `C` in a real normed space, its extended indicator is a convex
extended-real-valued function. -/
lemma extendedIndicator_isConvexFunction_of_convex (C : Set E) (hC : Convex ℝ C) :
    is_convex_function (δ_ C) := by
  -- Route correction: prove convexity from the real epigraph directly, instead of forcing the
  -- `toReal` bridge on a function that already has a simple epigraph description.
  rw [is_convex_function_iff_convex_real_epigraph]
  have hepigraph :
      {p : E × ℝ | (δ_ C) p.1 ≤ (p.2 : EReal)} = C ×ˢ Set.Ici (0 : ℝ) := by
    -- On `C`, the indicator is `0`; outside `C`, the epigraph condition is impossible.
    ext p
    by_cases hp : p.1 ∈ C
    · simp [hp]
    · simp [hp]
  simpa [hepigraph] using hC.prod (convex_Ici (0 : ℝ))

omit [NormedSpace ℝ E] in
/-- For a nonempty set `C` in a seminormed additive group, the infimal convolution of its
extended indicator with the norm has effective domain equal to the whole space. -/
lemma effectiveDomain_infimalConvolutionExtendedIndicatorNorm_eq_univ
    (C : Set E) (hCne : C.Nonempty) :
    effective_domain (δ_ C □ fun z : E ↦ (‖z‖ : EReal)) = Set.univ := by
  -- Rewrite every value as the finite real-cast distance to `C`.
  ext x
  rw [mem_effective_domain]
  rw [infimal_convolution_extendedIndicator_norm_eq_infDist C hCne x]
  simp

/-- For a convex set `C` in a real seminormed space, the distance function to `C` is convex on
the whole space, including the empty-set case. -/
theorem convexOn_infDist (C : Set E) (hC : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun x : E ↦ Metric.infDist x C) := by
  by_cases hCne : C.Nonempty
  · let g : E → EReal := δ_ C □ fun z : E ↦ (‖z‖ : EReal)
    have hg_convex : is_convex_function g := by
      -- Combine convexity of the indicator and convexity of the norm through the owner theorem.
      dsimp [g]
      exact infimal_convolution_is_convex (δ_ C) (fun z : E ↦ ‖z‖)
        (extendedIndicator_isConvexFunction_of_convex C hC) convexOn_univ_norm
    have hg_apply (x : E) : g x = (Metric.infDist x C : EReal) :=
      infimal_convolution_extendedIndicator_norm_eq_infDist C hCne x
    have hg_domain : effective_domain g = Set.univ :=
      effectiveDomain_infimalConvolutionExtendedIndicatorNorm_eq_univ C hCne
    have hg_toReal :
        ConvexOn ℝ (effective_domain g) (fun x : E ↦ (g x).toReal) := by
      -- The nonempty-set identity turns every value of `g` into the finite distance cast.
      refine convexOn_toReal_of_is_convex_function hg_convex ?_
      intro x _
      rw [hg_apply x]
      simp
    -- Rewrite the effective domain to `univ` and the finite-valued restriction to `Metric.infDist`.
    rw [hg_domain] at hg_toReal
    simpa only [hg_apply, EReal.toReal_coe] using hg_toReal
  · have hEmpty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hCne
    -- The distance to the empty set is identically zero, hence convex.
    simpa [hEmpty, Metric.infDist_empty] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))

end

end

section

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The extended indicator plus the norm of the displacement is the norm on
the set and `⊤` outside it. -/
lemma extendedIndicator_add_norm_eq_if {C : Set X} (x z : X) :
    extendedIndicator C z + (‖x - z‖ : EReal) =
      (by
        classical
        exact if z ∈ C then (‖x - z‖ : EReal) else ⊤) := by
  classical
  by_cases hz : z ∈ C
  · simp [hz]
  · rw [extendedIndicator_of_not_mem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [ite_eq_right hz]

/-- The infimal convolution of the norm with an extended indicator is the
extended-real infimum of the norms of displacements to points of the set. -/
lemma infimal_convolution_norm_extendedIndicator_eq_sInf_range {C : Set X}
    (x : X) :
    ((fun y : X => (‖y‖ : EReal)) □ extendedIndicator C) x =
      sInf (Set.range (fun z : C => (‖x - z‖ : EReal))) := by
  rw [infimal_convolution_eq_sInf_param]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    exact sInf_le ⟨z, by rw [extendedIndicator_of_mem z.property, zero_add]⟩
  · refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ C
    · rw [extendedIndicator_of_mem hz, zero_add]
      exact sInf_le (Set.mem_range_self (⟨z, hz⟩ : C))
    · rw [extendedIndicator_of_not_mem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top


/-- The extended-real infimum of the norms of displacements to a nonempty set
equals the point-to-set distance. -/
lemma sInf_range_norm_eq_infDist {C : Set X} (hCne : C.Nonempty) :
    ∀ x : X,
      sInf (Set.range (fun z : C => ((‖x - z‖ : Real) : EReal))) =
        ((Metric.infDist x C : Real) : EReal) := by
  classical
  intro x
  set S : Set EReal := Set.range (fun z : C => ((‖x - z‖ : Real) : EReal))
  have hle : ((Metric.infDist x C : Real) : EReal) ≤ sInf S := by
    refine le_sInf ?_
    intro r hr
    rcases hr with ⟨z, rfl⟩
    have hle' : Metric.infDist x C ≤ dist x z :=
      Metric.infDist_le_dist_of_mem z.property
    have hle'' :
        ((Metric.infDist x C : Real) : EReal) ≤ ((dist x z : Real) : EReal) :=
      (EReal.coe_le_coe_iff).2 hle'
    simpa [dist_eq_norm, S] using hle''
  have hle' : sInf S ≤ ((Metric.infDist x C : Real) : EReal) := by
    refine (EReal.le_of_forall_lt_iff_le).1 ?_
    intro z hz
    have hz' : Metric.infDist x C < z := (EReal.coe_lt_coe_iff).1 (by simpa using hz)
    rcases (Metric.infDist_lt_iff (x := x) (s := C) hCne).1 hz' with ⟨y, hyC, hdist⟩
    have hmem : ((‖x - y‖ : Real) : EReal) ∈ S := by
      exact ⟨⟨y, hyC⟩, rfl⟩
    have hle_s : sInf S ≤ ((‖x - y‖ : Real) : EReal) := sInf_le hmem
    have hlt : ((‖x - y‖ : Real) : EReal) < (z : EReal) := by
      have hdist' : ‖x - y‖ < z := by
        simpa [dist_eq_norm] using hdist
      exact (EReal.coe_lt_coe_iff).2 hdist'
    exact hle_s.trans hlt.le
  exact le_antisymm hle' hle

/-- For a nonempty set, the infimal convolution of the norm with its extended
indicator equals the real point-to-set distance coerced to `EReal`. -/
lemma infimal_convolution_norm_extendedIndicator_eq_infDist {C : Set X}
    (hCne : C.Nonempty) (x : X) :
    ((fun y : X => (‖y‖ : EReal)) □ extendedIndicator C) x =
      (Metric.infDist x C : EReal) := by
  rw [infimal_convolution_norm_extendedIndicator_eq_sInf_range, sInf_range_norm_eq_infDist hCne]

end

/-- The extended-real lift of the distance to a convex coordinate set is closed,
proper, and convex. -/
theorem ERealFunction.closedProperConvex_coe_infDist {n : ℕ}
    (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) :
    ERealFunction.ClosedConvexFunction (fun x => (Metric.infDist x C : EReal)) ∧
      ProperConvexFunctionOn Set.univ (fun x => (Metric.infDist x C : EReal)) := by
  have hconv := convexFunctionOn_of_convexOn_real (convexOn_infDist C hC)
  refine ⟨⟨hconv, lowerSemicontinuous_coe_real_toEReal
    (Metric.continuous_infDist_pt (s := C)).lowerSemicontinuous⟩, hconv, ?_, ?_⟩
  · exact ⟨(0, Metric.infDist 0 C), Set.mem_univ (0 : Fin n → ℝ), le_rfl⟩
  · exact fun x _ => EReal.coe_ne_bot (Metric.infDist x C)

/-- Translating the norm preserves proper convexity on `Set.univ`. -/
lemma properConvexFunctionOn_norm_sub {n : ℕ} (a : Fin n → ℝ) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun x => ((‖x - a‖ : ℝ) : EReal)) := by
  exact properConvexFunctionOn_translate a (properConvexFunctionOn_norm (n := n))

/-- The closure of the effective domain of the translated coordinate sup norm
`x ↦ ‖x - a‖` is the entire coordinate space, since the norm is finite everywhere. -/
lemma closure_effectiveDomain_norm_sub_eq_univ {n : ℕ} (a : Fin n → ℝ) :
    closure (effectiveDomain (Set.univ : Set (Fin n → ℝ))
      (fun x => ((‖x - a‖ : ℝ) : EReal))) = (Set.univ : Set (Fin n → ℝ)) := by
  rw [effectiveDomain_univ_coe_real (fun x : Fin n → ℝ => ‖x - a‖), closure_univ]
