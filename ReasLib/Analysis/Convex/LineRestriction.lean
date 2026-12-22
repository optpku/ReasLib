/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
public import ReasLib.Analysis.Convex.FunctionClosure.Segment
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
import ReasLib.Analysis.Convex.Integral
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Right derivatives of scalar convex functions

For extended-real convex functions on one real coordinate, the extended right derivative
uses the positive unit direction on the effective domain and assigns signed infinities
strictly to its left and right. On an open interval in the effective domain of a proper
convex function, its real image agrees with the right derivative of the real-valued profile.

Integrating the right derivatives shows that equality of derivatives gives equality of
increments. For closed proper convex profiles that vanish at zero, this gives equality
on a common finite open segment. Agreement on the open segment then gives agreement at
its endpoint by closedness. The module also describes the cutoff of the effective domain
along the unit segment and the infinite right derivative when the domain ends there.
-/

public section

open scoped Topology

namespace ERealConvex

/-- The extended scalar right derivative is `⊤` strictly to the right of the effective
domain and `⊥` strictly to its left. Elsewhere it is the upper directional derivative
in the positive unit direction. -/
@[expose] noncomputable def scalarRightDerivativeExtension (f : (Fin 1 → ℝ) → EReal)
    (x : ℝ) : EReal := by
  classical
  let D := (fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ f
  exact if ∀ y ∈ D, y < x then ⊤
    else if ∀ y ∈ D, x < y then ⊥
    else upperDirectionalDerivativeAt f (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1)

/-- At any scalar point of the effective domain, the extended right derivative equals
the upper directional derivative in the positive unit direction. -/
theorem scalarRightDerivativeExtension_of_mem_effectiveDomain (f : (Fin 1 → ℝ) → EReal)
    {x : ℝ} (hx : (fun _ : Fin 1 => x) ∈ effectiveDomain Set.univ f) :
    scalarRightDerivativeExtension f x =
      upperDirectionalDerivativeAt f (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1) := by
  let D := (fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ f
  have hRight : ¬ ∀ y ∈ D, y < x := fun h => (lt_irrefl x) (h x hx)
  have hLeft : ¬ ∀ y ∈ D, x < y := fun h => (lt_irrefl x) (h x hx)
  dsimp only [scalarRightDerivativeExtension]
  rw [ite_eq_right hRight, ite_eq_right hLeft]

/-- The real profile of a proper convex function on one coordinate is convex on any
positive-cutoff interval `(0, τ)` contained in its effective domain. -/
lemma scalarToReal_convexOn_Ioo
    {τ : ℝ} (_hTauPos : 0 < τ)
    (F : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F)) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) τ) (fun u : ℝ => (F (fun _ : Fin 1 => u)).toReal) := by
  have hconv := convexOn_toReal_of_is_convex_function
    ((convexFunctionOn_univ_iff_is_convex_function F).mp hproperF.1)
    (fun x _ => hproperF.2.2 x (Set.mem_univ x))
  rw [← effectiveDomain_univ_eq_effective_domain F] at hconv
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := ℝ) (M := ℝ)).symm
  have he : (fun t : ℝ => e t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    ext t i
    simp [e]
  have hpre := hconv.comp_linearMap e.toLinearEquiv.toLinearMap
  change ConvexOn ℝ (e ⁻¹' effectiveDomain Set.univ F) (fun t => (F (e t)).toReal) at hpre
  have hpre' : ConvexOn ℝ ((fun t : ℝ => fun _ : Fin 1 => t) ⁻¹' effectiveDomain Set.univ F)
      ((fun x => (F x).toReal) ∘ (fun t : ℝ => fun _ : Fin 1 => t)) := by
    rw [← he]
    exact hpre
  exact hpre'.subset hDomF (convex_Ioo 0 τ)

private theorem scalarDirectionalDifferenceQuotient
    (f : (Fin 1 → ℝ) → EReal) (x t : ℝ) :
    directionalDifferenceQuotientAt f (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1) t =
      (f (fun _ : Fin 1 => x + t) - f (fun _ : Fin 1 => x)) / (t : EReal) := by
  have hstep : (fun _ : Fin 1 => x) + t • (fun _ : Fin 1 => (1 : ℝ)) =
      (fun _ : Fin 1 => x + t) := by
    ext i
    simp
  simp [directionalDifferenceQuotientAt, hstep]

/-- At each point of a positive-cutoff open segment contained in the effective domain
of a proper convex function, the real profile's right derivative is the real image of the
extended scalar right derivative. -/
lemma scalarToReal_rightDeriv_eq
    {τ : ℝ} (_hTauPos : 0 < τ)
    (F : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F))
    {u : ℝ} (huIoo : u ∈ Set.Ioo (0 : ℝ) τ) :
    derivWithin (fun v : ℝ => (F (fun _ : Fin 1 => v)).toReal) (Set.Ioi u) u =
      (scalarRightDerivativeExtension F u).toReal := by
  have hf : ConvexFunction F := by
    -- Proper convexity on the whole line is the ambient convexity needed for directional quotients.
    simpa [ConvexFunction] using hproperF.1
  have hsubsetDom : Set.Ioo (0 : ℝ) τ ⊆ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F) := by
    -- The hypotheses already identify every cutoff-segment point with a finite point of `F`.
    intro v hv
    exact hDomF v hv
  have huInterior : u ∈ interior (((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F)) := by
    -- The whole open segment `(0,τ)` sits inside the scalar effective domain.
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo huIoo) hsubsetDom
  have huFiniteValue : F (fun _ : Fin 1 => u) ≠ (⊤ : EReal) ∧ F (fun _ : Fin 1 => u) ≠ (⊥ : EReal) := by
    -- Domain membership turns the base value into a genuine real number.
    exact
      ⟨mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin 1 → ℝ))) (f := F) (hDomF u huIoo),
        hproperF.2.2 _ (by simp)⟩
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := ℝ) (M := ℝ)).symm
  have he : (fun t : ℝ => e t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    ext t i
    simp [e]
  have huInt : (fun _ : Fin 1 => u) ∈ interior (effectiveDomain Set.univ F) := by
    have h : u ∈ interior (e.toHomeomorph ⁻¹' effectiveDomain Set.univ F) := by
      change u ∈ interior ((fun t : ℝ => e t) ⁻¹' effectiveDomain Set.univ F)
      rwa [he]
    rw [← e.toHomeomorph.preimage_interior] at h
    change e u ∈ interior (effectiveDomain Set.univ F) at h
    rw [← congrFun he u]
    exact h
  have hRightFinite := (subdifferential_domain_spec F hproperF
    (fun _ : Fin 1 => u)).2.2.2 huInt (fun _ : Fin 1 => 1)
  rcases convex_directionalDerivative_monotone_exists_and_sublinear
      F hf (fun _ : Fin 1 => u) huFiniteValue with
    ⟨hdirRight, _hpos, _hconv, _hzero, _hsymm⟩
  have hRightTendsto :
      Filter.Tendsto
        (directionalDifferenceQuotientAt F (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (upperDirectionalDerivativeAt F (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1))) := by
    -- The positive-step quotients converge to the upper derivative in direction one.
    simpa using (hdirRight (fun _ : Fin 1 => 1)).2.1
  have hRightToReal :
      Filter.Tendsto
        (fun t : ℝ => (directionalDifferenceQuotientAt F (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1) t).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds ((scalarRightDerivativeExtension F u).toReal)) := by
    rw [scalarRightDerivativeExtension_of_mem_effectiveDomain F (hDomF u huIoo)]
    exact (EReal.tendsto_toReal hRightFinite.1 hRightFinite.2).comp hRightTendsto
  have hSubTendsto :
      Filter.Tendsto (fun v : ℝ => v - u) (nhdsWithin u (Set.Ioi u))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
    -- Translating by `u` turns the strict-right neighborhood of `u` into the positive half-line.
    have hSubTendstoRaw :
        Filter.Tendsto (fun v : ℝ => v - u) (nhdsWithin u (Set.Ioi u))
          (nhdsWithin (u - u) (Set.Ioi (0 : ℝ))) := by
      exact
        (show ContinuousWithinAt (fun v : ℝ => v - u) (Set.Ioi u) u by fun_prop).tendsto_nhdsWithin
          (by
            intro v hv
            show v - u ∈ Set.Ioi (0 : ℝ)
            simpa [Set.Ioi, sub_pos] using hv)
    simpa using hSubTendstoRaw
  have hSmall : Set.Ioo u τ ∈ nhdsWithin u (Set.Ioi u) := by
    -- Close to `u`, every strict-right point still lies inside the ambient cutoff interval.
    have hIoi : Set.Ioi u ∈ nhdsWithin u (Set.Ioi u) := self_mem_nhdsWithin
    have hIio : Set.Iio τ ∈ nhdsWithin u (Set.Ioi u) :=
      nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Iio huIoo.2)
    have hInter : (Set.Ioi u ∩ Set.Iio τ) ∈ nhdsWithin u (Set.Ioi u) :=
      Filter.inter_mem hIoi hIio
    have hEqSet : Set.Ioo u τ = Set.Ioi u ∩ Set.Iio τ := by
      ext x
      simp [Set.Ioo, Set.Ioi, Set.Iio]
    rw [hEqSet]
    exact hInter
  have hSlopeEq :
      (fun v : ℝ => slope (fun x : ℝ => (F (fun _ : Fin 1 => x)).toReal) u v) =ᶠ[
          nhdsWithin u (Set.Ioi u)]
        fun v : ℝ => (directionalDifferenceQuotientAt F (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1) (v - u)).toReal := by
    -- On a sufficiently small strict-right neighborhood, the ordinary real slope is exactly the
    -- `toReal` image of the vector directional quotient.
    filter_upwards [hSmall] with v hv
    have hvIoo : v ∈ Set.Ioo (0 : ℝ) τ := by
      constructor
      · exact lt_of_lt_of_le huIoo.1 (le_of_lt hv.1)
      · exact hv.2
    have hvFinite : F (fun _ : Fin 1 => v) ≠ (⊤ : EReal) ∧ F (fun _ : Fin 1 => v) ≠ (⊥ : EReal) := by
      -- The neighborhood restriction keeps the comparison point in the scalar effective domain.
      exact
        ⟨mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin 1 → ℝ))) (f := F) (hDomF v hvIoo),
          hproperF.2.2 _ (by simp)⟩
    have hvu : v - u = -u + v := by
      ring
    have hSlopeRewrite :
        slope (fun x : ℝ => (F (fun _ : Fin 1 => x)).toReal) u v =
          ((F (fun _ : Fin 1 => (u + (-u + v))) - F (fun _ : Fin 1 => u)) / (((-u + v : ℝ)) : EReal)).toReal := by
      have hEqEReal :
          ((((F (fun _ : Fin 1 => v)).toReal - (F (fun _ : Fin 1 => u)).toReal) / (-u + v : ℝ) : ℝ) : EReal) =
            (F (fun _ : Fin 1 => v) - F (fun _ : Fin 1 => u)) / (((-u + v : ℝ)) : EReal) := by
        rw [EReal.coe_div, EReal.coe_sub, EReal.coe_toReal hvFinite.1 hvFinite.2,
          EReal.coe_toReal huFiniteValue.1 huFiniteValue.2]
      have hEqReal := congrArg EReal.toReal hEqEReal
      simpa [slope_def_field, hvu] using hEqReal
    simpa [scalarDirectionalDifferenceQuotient, hvu] using
      hSlopeRewrite
  have hSlopeTendsto :
      Filter.Tendsto (fun v : ℝ => slope (fun x : ℝ => (F (fun _ : Fin 1 => x)).toReal) u v)
        (nhdsWithin u (Set.Ioi u))
        (nhds ((scalarRightDerivativeExtension F u).toReal)) := by
    -- Transport the directional-quotient limit through the translation `v ↦ v - u`.
    exact (hRightToReal.comp hSubTendsto).congr' hSlopeEq.symm
  have hHasDeriv :
      HasDerivWithinAt (fun v : ℝ => (F (fun _ : Fin 1 => v)).toReal)
        ((scalarRightDerivativeExtension F u).toReal) (Set.Ioi u) u := by
    -- The slope characterization of one-sided differentiability packages the previous limit as the
    -- desired right derivative statement.
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).2 hSlopeTendsto
  -- The right half-line has unique tangent direction, so the derivative value is uniquely
  -- determined.
  exact hHasDeriv.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- Equal extended right derivatives on a common finite open cutoff interval of two proper convex
functions give equal oriented real increments between any two points of that interval. -/
lemma scalar_increment_eq_of_rightDeriv_eq_on_Ioo
    (F G : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    {τ : ℝ} (hTauPos : 0 < τ)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain F)
    (hDomG : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain G)
    (hRightEq : ∀ u ∈ Set.Ioo (0 : ℝ) τ,
      ERealFunction.rightDerivativeExtension F u = ERealFunction.rightDerivativeExtension G u)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) τ) (ht : t ∈ Set.Ioo (0 : ℝ) τ) :
    (F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => s)).toReal =
      (G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => s)).toReal := by
  have hs' : s ∈ interior (Set.Ioo (0 : ℝ) τ) := by simpa only [interior_Ioo] using hs
  have ht' : t ∈ interior (Set.Ioo (0 : ℝ) τ) := by simpa only [interior_Ioo] using ht
  rw [(scalarToReal_convexOn_Ioo hTauPos F hproperF hDomF).sub_eq_intervalIntegral_rightDeriv hs' ht',
      (scalarToReal_convexOn_Ioo hTauPos G hproperG hDomG).sub_eq_intervalIntegral_rightDeriv hs' ht']
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro u hu
  have huIoo : u ∈ Set.Ioo (0 : ℝ) τ :=
    ⟨(lt_min hs.1 ht.1).trans hu.1, lt_of_le_of_lt hu.2 (max_lt hs.2 ht.2)⟩
  have hEq : scalarRightDerivativeExtension F u = scalarRightDerivativeExtension G u :=
    hRightEq u huIoo
  rw [scalarToReal_rightDeriv_eq hTauPos F hproperF hDomF huIoo,
    scalarToReal_rightDeriv_eq hTauPos G hproperG hDomG huIoo, hEq]

/-- Equal extended right derivatives on a common finite open unit segment of two
closed proper convex functions give equal oriented real increments between any two interior points. -/
lemma scalar_increment_eq_of_rightDeriv_eq
    (F G : (Fin 1 → ℝ) → EReal)
    (_hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (_hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F))
    (hDomG : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ G))
    (hRightEq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      scalarRightDerivativeExtension F u = scalarRightDerivativeExtension G u)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => s)).toReal =
      (G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => s)).toReal := by
  exact scalar_increment_eq_of_rightDeriv_eq_on_Ioo F G hproperF hproperG
    zero_lt_one hDomF hDomG hRightEq hs ht

private theorem scalar_tendsto_leftEndpoint
    (f : (Fin 1 → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn Set.univ f)
    {t : ℝ} (htDom : (fun _ : Fin 1 => t) ∈ effectiveDomain Set.univ f) (ht : 0 < t) :
    Filter.Tendsto (fun s : ℝ => f (fun _ : Fin 1 => s))
      (nhdsWithin 0 (Set.Ioo 0 t)) (nhds (f (fun _ : Fin 1 => 0))) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)
  have hseg : Filter.Tendsto
      (fun u : ℝ => f ((1 - u) • (fun _ : Fin 1 => t)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (f 0)) := by
    simpa [e] using closedProperConvexFunction_eq_limit_along_segment hclosed hproper
      (x := e.symm (fun _ => t)) (by simpa [e] using htDom) (e.symm 0)
  let g := fun s : ℝ => (t - s) / t
  have hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 t)) (nhdsWithin 1 (Set.Iio 1)) := by
    have hc : ContinuousWithinAt g (Set.Ioo 0 t) 0 := by
      dsimp [g]
      fun_prop
    have hmaps : Set.MapsTo g (Set.Ioo 0 t) (Set.Iio 1) := by
      intro s hs
      exact (div_lt_iff₀ ht).2 (by linarith [hs.1])
    simpa [g, ht.ne'] using hc.tendsto_nhdsWithin hmaps
  apply (hseg.comp hg).congr'
  refine Filter.Eventually.of_forall fun s => congrArg f ?_
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, g]
  field_simp [ht.ne']
  ring

/-- Two closed proper convex scalar profiles finite on an open segment and vanishing at
zero agree there if all of their oriented real increments on the segment agree. -/
lemma scalar_eqOn_Ioo_of_increment_eq_of_zero
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    {τ : ℝ}
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F))
    (hDomG : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ G))
    (hIncrement : ∀ s ∈ Set.Ioo (0 : ℝ) τ, ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      (F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => s)).toReal =
        (G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => s)).toReal) :
    ∀ t ∈ Set.Ioo (0 : ℝ) τ, F (fun _ : Fin 1 => t) = G (fun _ : Fin 1 => t) := by
  intro t ht
  have hZeroFiniteF : F (fun _ : Fin 1 => 0) ≠ (⊤ : EReal) ∧ F (fun _ : Fin 1 => 0) ≠ (⊥ : EReal) := by
    -- The normalization at the scalar origin provides a finite base point for `F`.
    simp [hF0]
  have hZeroFiniteG : G (fun _ : Fin 1 => 0) ≠ (⊤ : EReal) ∧ G (fun _ : Fin 1 => 0) ≠ (⊥ : EReal) := by
    -- The same normalization is available for `G`.
    simp [hG0]
  have hTFiniteF : F (fun _ : Fin 1 => t) ≠ (⊤ : EReal) ∧ F (fun _ : Fin 1 => t) ≠ (⊥ : EReal) := by
    -- Interior scalar-domain membership makes the endpoint value finite.
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin 1 → ℝ))) (f := F) (hDomF t ht),
        hproperF.2.2 _ (by simp)⟩
  have hTFiniteG : G (fun _ : Fin 1 => t) ≠ (⊤ : EReal) ∧ G (fun _ : Fin 1 => t) ≠ (⊥ : EReal) := by
    -- The same finiteness clause holds for `G`.
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin 1 → ℝ))) (f := G) (hDomG t ht),
        hproperG.2.2 _ (by simp)⟩
  have hLimitF :
      Filter.Tendsto (fun s : ℝ => F (fun _ : Fin 1 => s)) (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
        (nhds (F (fun _ : Fin 1 => 0))) :=
    scalar_tendsto_leftEndpoint F hclosedF hproperF (hDomF t ht) ht.1
  have hLimitG :
      Filter.Tendsto (fun s : ℝ => G (fun _ : Fin 1 => s)) (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
        (nhds (G (fun _ : Fin 1 => 0))) :=
    scalar_tendsto_leftEndpoint G hclosedG hproperG (hDomG t ht) ht.1
  have hToRealF :
      Filter.Tendsto (fun s : ℝ => (F (fun _ : Fin 1 => s)).toReal) (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
        (nhds ((F (fun _ : Fin 1 => 0)).toReal)) := by
    -- Transport the segment limit through `toReal` at the finite base point of `F`.
    exact (EReal.tendsto_toReal hZeroFiniteF.1 hZeroFiniteF.2).comp hLimitF
  have hToRealG :
      Filter.Tendsto (fun s : ℝ => (G (fun _ : Fin 1 => s)).toReal) (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
        (nhds ((G (fun _ : Fin 1 => 0)).toReal)) := by
    -- The same `toReal` transport applies to `G`.
    exact (EReal.tendsto_toReal hZeroFiniteG.1 hZeroFiniteG.2).comp hLimitG
  let HF : ℝ → ℝ := fun s => (F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => s)).toReal
  let HG : ℝ → ℝ := fun s => (G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => s)).toReal
  have hHF :
      Filter.Tendsto HF (nhdsWithin 0 (Set.Ioo (0 : ℝ) t)) (nhds ((F (fun _ : Fin 1 => t)).toReal)) := by
    -- Sending the left endpoint to `0` collapses the increment of `F` to the value at `t`.
    have :
        Filter.Tendsto (fun s : ℝ => (F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => s)).toReal)
          (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
          (nhds ((F (fun _ : Fin 1 => t)).toReal - (F (fun _ : Fin 1 => 0)).toReal)) := by
      exact tendsto_const_nhds.sub hToRealF
    simpa [HF, hF0] using this
  have hHG :
      Filter.Tendsto HG (nhdsWithin 0 (Set.Ioo (0 : ℝ) t)) (nhds ((G (fun _ : Fin 1 => t)).toReal)) := by
    -- The same endpoint degeneration holds for `G`.
    have :
        Filter.Tendsto (fun s : ℝ => (G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => s)).toReal)
          (nhdsWithin 0 (Set.Ioo (0 : ℝ) t))
          (nhds ((G (fun _ : Fin 1 => t)).toReal - (G (fun _ : Fin 1 => 0)).toReal)) := by
      exact tendsto_const_nhds.sub hToRealG
    simpa [HG, hG0] using this
  have hEventuallyEq : HF =ᶠ[nhdsWithin 0 (Set.Ioo (0 : ℝ) t)] HG := by
    -- The increments agree for every interior starting point `s < t`.
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hIncrement s ⟨hs.1, lt_trans hs.2 ht.2⟩ t ht
  have hnebot : (nhdsWithin 0 (Set.Ioo (0 : ℝ) t)).NeBot := by
    -- The left endpoint belongs to the closure of every nontrivial open segment `(0,t)` with `t > 0`.
    exact
      (mem_closure_iff_nhdsWithin_neBot).1 (by
        have hclosure : closure (Set.Ioo (0 : ℝ) t) = Set.Icc (0 : ℝ) t := by
          simpa [min_eq_left (le_of_lt ht.1), max_eq_right (le_of_lt ht.1)] using
            (closure_Ioo (a := (0 : ℝ)) (b := t) ht.1.ne'.symm)
        simpa [hclosure] using (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) t by simp [le_of_lt ht.1]))
  have hHF' :
      Filter.Tendsto HF (nhdsWithin 0 (Set.Ioo (0 : ℝ) t)) (nhds ((G (fun _ : Fin 1 => t)).toReal)) := by
    -- Replace the increment profile of `F` by the eventually equal increment profile of `G`.
    exact Filter.Tendsto.congr' hEventuallyEq.symm hHG
  have hEqReal : (F (fun _ : Fin 1 => t)).toReal = (G (fun _ : Fin 1 => t)).toReal := by
    exact tendsto_nhds_unique' hnebot hHF hHF'
  calc
    F (fun _ : Fin 1 => t) = (((F (fun _ : Fin 1 => t)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hTFiniteF.1 hTFiniteF.2]
    _ = (((G (fun _ : Fin 1 => t)).toReal : ℝ) : EReal) := by
      exact congrArg (fun r : ℝ => (r : EReal)) hEqReal
    _ = G (fun _ : Fin 1 => t) := by
      rw [EReal.coe_toReal hTFiniteG.1 hTFiniteG.2]

/-- Two closed proper convex scalar functions that vanish at zero and have equal extended right
derivatives on a common finite open cutoff interval agree throughout that interval. -/
lemma scalar_eqOn_Ioo_of_rightDeriv_eq_of_zero_at_cutoff
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    {τ : ℝ} (hTauPos : 0 < τ)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain F)
    (hDomG : ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain G)
    (hRightEq : ∀ u ∈ Set.Ioo (0 : ℝ) τ,
      ERealFunction.rightDerivativeExtension F u = ERealFunction.rightDerivativeExtension G u) :
    ∀ t ∈ Set.Ioo (0 : ℝ) τ, F (fun _ : Fin 1 => t) = G (fun _ : Fin 1 => t) := by
  exact scalar_eqOn_Ioo_of_increment_eq_of_zero F G hclosedF hproperF hclosedG hproperG
    hF0 hG0 hDomF hDomG (fun _ hs _ ht =>
      scalar_increment_eq_of_rightDeriv_eq_on_Ioo F G hproperF hproperG hTauPos
        hDomF hDomG hRightEq hs ht)

/-- Two closed proper convex functions on one coordinate that vanish at zero and have
equal extended right derivatives on a common finite open unit segment agree throughout that segment. -/
lemma scalar_eqOn_Ioo_of_rightDeriv_eq_of_zero
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hDomF : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ F))
    (hDomG : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ((fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' effectiveDomain Set.univ G))
    (hRightEq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      scalarRightDerivativeExtension F u = scalarRightDerivativeExtension G u) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, F (fun _ : Fin 1 => t) = G (fun _ : Fin 1 => t) := by
  exact scalar_eqOn_Ioo_of_rightDeriv_eq_of_zero_at_cutoff F G hclosedF hproperF hclosedG
    hproperG zero_lt_one hF0 hG0 hDomF hDomG hRightEq

/-- Closed proper convex scalar functions that vanish at zero and agree on the open segment to a
positive cutoff have the same extended-real value at the cutoff. -/
lemma scalar_eq_at_cutoff_of_eqOn_Ioo
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    {τ : ℝ} (hTauPos : 0 < τ)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hEqIoo : ∀ u ∈ Set.Ioo (0 : ℝ) τ, F (fun _ : Fin 1 => u) = G (fun _ : Fin 1 => u)) :
    F (fun _ : Fin 1 => τ) = G (fun _ : Fin 1 => τ) := by
  have h0F : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F := by
    -- The scalar normalization makes the base point finite for the segment-limit theorem.
    simp [ERealFunction.scalarEffectiveDomain, effectiveDomain_eq, hF0]
  have h0G : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G := by
    -- The same normalization is available on the `G` side.
    simp [ERealFunction.scalarEffectiveDomain, effectiveDomain_eq, hG0]
  let e : EuclideanSpace Real (Fin 1) ≃L[Real] (Fin 1 → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)
  let x0E : EuclideanSpace Real (Fin 1) := e.symm (fun _ : Fin 1 => 0)
  let xτE : EuclideanSpace Real (Fin 1) := e.symm (fun _ : Fin 1 => τ)
  have hsegF0 :
      Filter.Tendsto
        (fun t : ℝ => F ((1 - t) • (fun _ : Fin 1 => 0) + t • (fun _ : Fin 1 => τ)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (F (fun _ : Fin 1 => τ))) := by
    -- The segment-limit theorem computes the left limit at the cutoff endpoint along the scalar segment.
    simpa [x0E, xτE, e] using
      (closedProperConvexFunction_eq_limit_along_segment
        (f := F) hclosedF hproperF (x := x0E) h0F xτE)
  have hsegF :
      Filter.Tendsto (fun t : ℝ => F (fun _ : Fin 1 => t * τ)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (F (fun _ : Fin 1 => τ))) := by
    -- Along the normalized segment, the affine interpolation is exactly `scalarPoint (t * τ)`.
    convert hsegF0 using 1
    funext t
    congr 1
    ext i
    simp [mul_comm]
  have hsegG0 :
      Filter.Tendsto
        (fun t : ℝ => G ((1 - t) • (fun _ : Fin 1 => 0) + t • (fun _ : Fin 1 => τ)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (G (fun _ : Fin 1 => τ))) := by
    -- The same scalar endpoint limit holds for `G`.
    simpa [x0E, xτE, e] using
      (closedProperConvexFunction_eq_limit_along_segment
        (f := G) hclosedG hproperG (x := x0E) h0G xτE)
  have hsegG :
      Filter.Tendsto (fun t : ℝ => G (fun _ : Fin 1 => t * τ)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (G (fun _ : Fin 1 => τ))) := by
    -- Again, the interpolating path is just the rescaled scalar point itself.
    convert hsegG0 using 1
    funext t
    congr 1
    ext i
    simp [mul_comm]
  have hEventuallyEq :
      (fun t : ℝ => F (fun _ : Fin 1 => t * τ)) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        (fun t : ℝ => G (fun _ : Fin 1 => t * τ)) := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) := by
      -- Points sufficiently close to `1` from the left automatically lie in `Set.Ioo (0,1)`.
      rw [nhdsWithin]
      show Set.Ioo (0 : ℝ) 1 ∈ nhds (1 : ℝ) ⊓ Filter.principal (Set.Iio (1 : ℝ))
      refine Filter.mem_inf_of_inter
        (s := Set.Ioi (0 : ℝ)) (t := Set.Iio (1 : ℝ)) (u := Set.Ioo (0 : ℝ) 1)
        (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)) ?_ ?_
      · simp
      · intro t ht
        exact ht
    filter_upwards [hIoo] with t ht
    have htTau : t * τ ∈ Set.Ioo (0 : ℝ) τ := by
      constructor
      · exact mul_pos ht.1 hTauPos
      · exact (mul_lt_mul_of_pos_right ht.2 hTauPos).trans_eq (one_mul τ)
    exact hEqIoo (t * τ) htTau
  have hEqLimitF :
      Filter.Tendsto (fun t : ℝ => F (fun _ : Fin 1 => t * τ)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (G (fun _ : Fin 1 => τ))) := by
    -- Replace `F` by the eventually equal profile `G` before taking the cutoff-endpoint limit.
    exact Filter.Tendsto.congr' hEventuallyEq.symm hsegG
  -- A `T₂` target has unique limits along the same nontrivial filter.
  exact tendsto_nhds_unique hsegF hEqLimitF

/-- Closed proper convex functions on one coordinate that vanish at zero and agree
on `(0, 1)` have the same extended-real value at one. -/
lemma scalar_eq_one_of_eqOn_Ioo
    (F G : (Fin 1 → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hEqIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F (fun _ : Fin 1 => t) = G (fun _ : Fin 1 => t)) :
    F (fun _ : Fin 1 => 1) = G (fun _ : Fin 1 => 1) := by
  exact scalar_eq_at_cutoff_of_eqOn_Ioo F G hclosedF hproperF hclosedG hproperG
    zero_lt_one hF0 hG0 hEqIoo

/-- The scalar effective domain of a convex function on one coordinate is convex. -/
lemma scalarEffectiveDomain_convex (F : (Fin 1 → ℝ) → EReal)
    (hF : ConvexFunction F) : Convex ℝ (ERealFunction.scalarEffectiveDomain F) := by
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := ℝ) (M := ℝ)).symm
  have he : (fun t : ℝ => e t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
    ext t i
    simp [e]
  have hpre := (effectiveDomain_convex (S := Set.univ) hF).linear_preimage e.toLinearEquiv.toLinearMap
  change Convex ℝ ((fun t : ℝ => e t) ⁻¹' effectiveDomain Set.univ F) at hpre
  rw [he] at hpre
  exact hpre

/-- A scalar point outside the effective domain has value `⊤`. -/
lemma scalar_eq_top_of_not_mem_effectiveDomain
    (H : (Fin 1 → ℝ) → EReal)
    {t : ℝ} (htOff : t ∉ ERealFunction.scalarEffectiveDomain H) :
    H (fun _ : Fin 1 => t) = (⊤ : EReal) := by
  exact not_lt_top_iff.mp (fun h => htOff (ERealFunction.mem_scalarEffectiveDomain.mpr h))

/-- If a proper convex scalar function vanishes at zero and one is outside its effective domain,
then one lies strictly to the right of every point of the domain. -/
lemma scalar_one_rightOfDomain_of_not_mem
    (F : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (h1Off : (1 : ℝ) ∉ ERealFunction.scalarEffectiveDomain F) :
    ERealFunction.IsRightOfScalarEffectiveDomain F 1 := by
  have h0 : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F :=
    ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hF0])
  intro w hw
  by_contra! hw'
  exact h1Off ((scalarEffectiveDomain_convex F hproperF.1).ordConnected.out h0 hw
    ⟨zero_le_one, hw'⟩)

/-- Every positive point below the supremum of the scalar effective domain truncated to `[0, 1]`
belongs to the domain of the proper convex function normalized at zero. -/
lemma scalar_mem_effectiveDomain_lt_cutoff
    (F : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (sSup (ERealFunction.scalarEffectiveDomain F ∩ Set.Icc (0 : ℝ) 1))) :
    u ∈ ERealFunction.scalarEffectiveDomain F := by
  let S : Set ℝ := ERealFunction.scalarEffectiveDomain F ∩ Set.Icc (0 : ℝ) 1
  have h0DomF : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F := by
    -- The normalization at `0` gives the base point of the cutoff set.
    exact ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hF0])
  have h0MemS : (0 : ℝ) ∈ S := by
    -- The cutoff set is nonempty because it contains the origin.
    exact ⟨h0DomF, by simp⟩
  have hSNonempty : S.Nonempty := ⟨0, h0MemS⟩
  rcases exists_lt_of_lt_csSup hSNonempty hu.2 with ⟨w, hwS, huw⟩
  have hwDomF : w ∈ ERealFunction.scalarEffectiveDomain F := hwS.1
  have hConvDomF :
      Convex ℝ (ERealFunction.scalarEffectiveDomain F) :=
    scalarEffectiveDomain_convex F hproperF.1
  -- Convexity fills in every point between the known domain points `0` and `w`.
  exact
    (hConvDomF.ordConnected.out h0DomF hwDomF)
      ⟨le_of_lt hu.1, le_of_lt huw⟩

/-- For scalar proper convex functions vanishing at zero, the supremum of the first effective
domain truncated to `[0, 1]` bounds its initial segment and belongs to the second domain if
the second contains one. If the first domain excludes one, all points between the supremum
and one lie strictly to its right. -/
lemma scalar_effectiveDomain_cutoff
    (F G : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (h1OffF : (1 : ℝ) ∉ ERealFunction.scalarEffectiveDomain F)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (h1DomG : (1 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G) :
    let τ := sSup (ERealFunction.scalarEffectiveDomain F ∩ Set.Icc (0 : ℝ) 1)
    0 ≤ τ ∧ τ ≤ 1 ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain F) ∧
      τ ∈ ERealFunction.scalarEffectiveDomain G ∧
      (∀ z ∈ Set.Ioo τ 1, ERealFunction.IsRightOfScalarEffectiveDomain F z) := by
  let S : Set ℝ := ERealFunction.scalarEffectiveDomain F ∩ Set.Icc (0 : ℝ) 1
  let τ : ℝ := sSup S
  have h0DomF : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F := by
    -- The cutoff set starts at the normalized base point.
    exact ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hF0])
  have h0MemS : (0 : ℝ) ∈ S := by
    -- Hence the cutoff set is nonempty.
    exact ⟨h0DomF, by simp⟩
  have hSNonempty : S.Nonempty := ⟨0, h0MemS⟩
  have hSBddAbove : BddAbove S := ⟨1, by
    intro t ht
    exact ht.2.2⟩
  have hTauNonneg : 0 ≤ τ := by
    -- The supremum dominates the known point `0`.
    exact le_csSup hSBddAbove h0MemS
  have hTauLeOne : τ ≤ 1 := by
    -- Every point of the cutoff set lies in `[0,1]`.
    exact csSup_le hSNonempty (fun t ht => ht.2.2)
  have hInitialSegment :
      ∀ u ∈ Set.Ioo (0 : ℝ) τ, u ∈ ERealFunction.scalarEffectiveDomain F := by
    intro u hu
    -- Any strict-left point can be recovered from a slightly larger cutoff witness.
    simpa [τ, S] using
      scalar_mem_effectiveDomain_lt_cutoff
        F hproperF hF0 hu
  have h0DomG : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G := by
    -- The same normalization puts `0` in the scalar effective domain of `G`.
    exact ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hG0])
  have hConvDomG :
      Convex ℝ (ERealFunction.scalarEffectiveDomain G) :=
    scalarEffectiveDomain_convex G hproperG.1
  have hTauDomG : τ ∈ ERealFunction.scalarEffectiveDomain G := by
    -- Since `G` is finite at both `0` and `1`, convexity keeps it finite at the cutoff.
    exact (hConvDomG.ordConnected.out h0DomG h1DomG) ⟨hTauNonneg, hTauLeOne⟩
  have hRightAtOne :
      ERealFunction.IsRightOfScalarEffectiveDomain F 1 :=
    scalar_one_rightOfDomain_of_not_mem
      F hproperF hF0 h1OffF
  have hRightOfCutoff :
      ∀ z ∈ Set.Ioo τ 1, ERealFunction.IsRightOfScalarEffectiveDomain F z := by
    intro z hz
    -- Any domain point of `F` lies either at or left of `0`, or else inside the cutoff set `S`.
    intro w hwDomF
    by_cases hwNonpos : w ≤ 0
    · exact lt_of_le_of_lt hwNonpos (lt_of_le_of_lt hTauNonneg hz.1)
    · have hwPos : 0 < w := lt_of_not_ge hwNonpos
      have hwLtOne : w < 1 := hRightAtOne w hwDomF
      have hwMemS : w ∈ S := ⟨hwDomF, ⟨le_of_lt hwPos, le_of_lt hwLtOne⟩⟩
      have hwLeTau : w ≤ τ := le_csSup hSBddAbove hwMemS
      exact lt_of_le_of_lt hwLeTau hz.1
  exact ⟨hTauNonneg, hTauLeOne, hInitialSegment, hTauDomG, hRightOfCutoff⟩

/-- If all points between a cutoff and one lie strictly to the right of the scalar effective
domain, the extended right derivative at the cutoff is `⊤`. -/
lemma scalar_rightDeriv_eq_top_of_rightExterior_tail
    (F : (Fin 1 → ℝ) → EReal)
    (_hclosedF : ERealFunction.ClosedConvexFunction F)
    (_hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    {τ : ℝ} (hTauLtOne : τ < 1)
    (hRightOfCutoff : ∀ z ∈ Set.Ioo τ 1, ERealFunction.IsRightOfScalarEffectiveDomain F z) :
    ERealFunction.rightDerivativeExtension F τ = (⊤ : EReal) := by
  classical
  have hbound (w : ℝ) (hw : w ∈ ERealFunction.scalarEffectiveDomain F) : w ≤ τ := by
    by_contra! hτw
    have hz : τ < min w 1 := lt_min hτw hTauLtOne
    obtain ⟨z, hτz, hzw⟩ := exists_between hz
    exact (not_lt_of_ge ((le_of_lt hzw).trans (min_le_left w 1)))
      (hRightOfCutoff z ⟨hτz, hzw.trans_le (min_le_right w 1)⟩ w hw)
  by_cases hτ : τ ∈ ERealFunction.scalarEffectiveDomain F
  · rw [ERealFunction.rightDerivativeExtension_of_mem hτ, upperDirectionalDerivativeAt]
    have hq (t : ℝ) (ht : 0 < t) :
        directionalDifferenceQuotientAt F (fun _ : Fin 1 => τ) (fun _ : Fin 1 => 1) t = ⊤ := by
      rw [scalarDirectionalDifferenceQuotient, scalar_eq_top_of_not_mem_effectiveDomain F
        (fun h => (not_le_of_gt (lt_add_of_pos_right τ ht)) (hbound _ h)),
        EReal.top_sub (ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hτ))]
      exact EReal.top_div_of_pos_ne_top (by exact_mod_cast ht) (by simp)
    apply top_unique
    refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, ht, hta⟩ := exists_between (show 0 < a from ha)
    exact le_sSup ⟨t, ht, hta, (hq t ht).symm⟩
  · have hright : ERealFunction.IsRightOfScalarEffectiveDomain F τ :=
      fun w hw => lt_of_le_of_ne (hbound w hw) (fun he => hτ (he ▸ hw))
    simp [ERealFunction.rightDerivativeExtension, hright]

end ERealConvex
