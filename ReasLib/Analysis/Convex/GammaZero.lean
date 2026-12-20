/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Proper lower semicontinuous convex functions

The class `Γ₀(H)` consists of lower semicontinuous functions with values in
`(-∞, +∞]` that satisfy Jensen's inequality on a nonempty effective domain.
Their real-height epigraphs and sublevel sets are convex. On sequential spaces,
the module relates this class to the extended-real formulation `gamma H`
by imposing properness.

Addition preserves membership when the effective domains meet. Precomposition
by a continuous affine map preserves membership when its range meets the
effective domain, in particular for continuous linear equivalences.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

universe u v

namespace ERealFunction

variable {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]

/-- `Γ₀(H)` is the set of lower semicontinuous `]-∞,+∞]`-valued functions on `H` that
are Jensen convex on their nonempty effective domains. These conditions ensure properness. -/
def gammaZero (H : Type u) [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] :
    Set (H → Set.Ioi (⊥ : EReal)) :=
  {f | LowerSemicontinuous (fun x : H ↦ (f x : EReal)) ∧ IsConvexOn f (effectiveDomain f)}

notation "Γ₀(" H ")" => gammaZero H

/-- Membership in `Γ₀(H)` means lower semicontinuity together with Jensen convexity on the
nonempty effective domain. -/
@[simp] theorem mem_gammaZero_iff {f : H → Set.Ioi (⊥ : EReal)} :
    f ∈ Γ₀(H) ↔
      LowerSemicontinuous (fun x : H ↦ (f x : EReal)) ∧ IsConvexOn f (effectiveDomain f) :=
  Iff.rfl

/-- Precomposing a `Γ₀(K)` function with a continuous linear equivalence preserves membership in
`Γ₀`. -/
theorem mem_gammaZero_comp_continuousLinearEquiv
    {K : Type v} [TopologicalSpace K] [AddCommGroup K] [Module ℝ K]
    {f : K → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(K))
    (e : H ≃L[ℝ] K) :
    f ∘ e ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff] at hf ⊢
  constructor
  · exact hf.1.comp e.continuous
  · refine ⟨?_, subset_rfl, ?_⟩
    · rcases hf.2.nonempty with ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      rw [mem_effectiveDomain_iff] at hy ⊢
      simpa [Function.comp] using hy
    · intro x hx y hy a ha0 ha1
      have hx' : e x ∈ effectiveDomain f := by
        rw [mem_effectiveDomain_iff] at hx ⊢
        simpa [Function.comp] using hx
      have hy' : e y ∈ effectiveDomain f := by
        rw [mem_effectiveDomain_iff] at hy ⊢
        simpa [Function.comp] using hy
      simpa [Function.comp, map_add, map_smul] using
        hf.2.ineq (x := e x) hx' (y := e y) hy' (α := a) ha0 ha1

/-- A proper member of `gamma H` becomes a member of `Γ₀(H)` through `properIoi`. -/
theorem properIoi_mem_gammaZero_of_mem_gamma
    [SequentialSpace H] {f : H → EReal} (hproper : IsProperExtendedRealFunction f)
    (hf : f ∈ gamma H) : properIoi f hproper ∈ Γ₀(H) := by
  rw [mem_gamma_iff] at hf
  rw [mem_gammaZero_iff]
  refine ⟨hf.2, hproper.effective_domain_nonempty, subset_rfl, ?_⟩
  intro x _ y _ a ha0 ha1
  exact hf.1 ha0.le ha1.le

/-- A real-valued function whose extended-real lift belongs to `gamma H` yields a member of
`Γ₀(H)` by packaging its values in `]-∞,+∞]`. -/
theorem toEReal_mem_gammaZero_of_mem_gamma
    [SequentialSpace H] {f : H → ℝ} (hf : (fun x : H ↦ (f x : EReal)) ∈ gamma H) :
    properIoi f.toEReal (Function.toEReal_isProper f) ∈ Γ₀(H) :=
  properIoi_mem_gammaZero_of_mem_gamma (Function.toEReal_isProper f) hf

/-- The underlying extended-real-valued function of a member of `Γ₀(H)` belongs to
`gamma H` when `H` is sequential. -/
theorem asEReal_mem_gamma_of_mem_gammaZero
    [SequentialSpace H] {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    f.asEReal ∈ gamma H := by
  rw [mem_gamma_iff]
  exact ⟨isConvex_of_convex_epigraph f hf.2.convex_realEpigraph, hf.1⟩

/-- A member of `Γ₀(H)` never takes the value `⊥` and has nonempty effective domain. -/
theorem isProper_of_mem_gammaZero {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    IsProperExtendedRealFunction (fun x : H ↦ (f x : EReal)) :=
  ⟨fun x ↦ (f x).2.ne', hf.2.nonempty⟩

/-- The underlying extended-real-valued function of a member of `Γ₀(H)` has a convex
real-height epigraph. -/
theorem convex_epigraph_asEReal_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    Convex ℝ (realEpigraph f.asEReal) :=
  hf.2.convex_realEpigraph

/-- Every real sublevel set of a member of `Γ₀(H)` is convex. -/
theorem convex_lowerLevelSet_asEReal_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (ξ : ℝ) :
    Convex ℝ (realSublevelSet f.asEReal ξ) :=
  convex_lowerLevelSet_of_convex_epigraph f.asEReal
    (convex_epigraph_asEReal_of_mem_gammaZero hf) ξ

/-- The pointwise sum of two members of `Γ₀(H)` again belongs to `Γ₀(H)` as soon as their
effective domains meet. -/
-- Proof sketch: lower semicontinuity is preserved by pointwise addition, and Jensen convexity of
-- the sum is obtained by adding the Jensen inequalities for the two summands after rewriting the
-- effective-domain condition componentwise.
theorem pointwiseAdd_mem_gammaZero
    (f g : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    f + g ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨?_, ?_⟩
  · -- Lower semicontinuity is preserved by pointwise addition of the extended-real representatives.
    simpa only [add_apply] using hf.1.ereal_add hg.1
  · -- Apply the two Jensen inequalities at common effective-domain points.
    refine ⟨effectiveDomain_add_nonempty_of_inter_nonempty f g hdom, subset_rfl, ?_⟩
    intro x hx y hy α hα hα_lt_one
    rcases (mem_effectiveDomain_pointwiseAdd_iff f g x).1 hx with ⟨hx_f, hx_g⟩
    rcases (mem_effectiveDomain_pointwiseAdd_iff f g y).1 hy with ⟨hy_f, hy_g⟩
    calc
      (pointwiseAdd f g (α • x + (1 - α) • y) : EReal)
          = (f (α • x + (1 - α) • y) : EReal) +
              (g (α • x + (1 - α) • y) : EReal) :=
            pointwiseAdd_apply f g (α • x + (1 - α) • y)
      _ ≤ ((α : EReal) * (f x : EReal) + (((1 - α : ℝ) : EReal) * (f y : EReal))) +
            ((α : EReal) * (g x : EReal) + (((1 - α : ℝ) : EReal) * (g y : EReal))) := by
            exact add_le_add (hf.2.ineq hx_f hy_f hα hα_lt_one) (hg.2.ineq hx_g hy_g hα hα_lt_one)
      _ = (α : EReal) * ((f x : EReal) + (g x : EReal)) +
            (((1 - α : ℝ) : EReal) * ((f y : EReal) + (g y : EReal))) := by
            have hα_nonneg : (0 : EReal) ≤ (α : EReal) := EReal.coe_nonneg.mpr hα.le
            have hβ_nonneg : (0 : EReal) ≤ (((1 - α : ℝ) : EReal)) :=
              EReal.coe_nonneg.mpr (sub_nonneg.mpr hα_lt_one.le)
            have hα_ne_top : (α : EReal) ≠ ⊤ := EReal.coe_ne_top α
            have hβ_ne_top : (((1 - α : ℝ) : EReal)) ≠ ⊤ := EReal.coe_ne_top (1 - α)
            rw [EReal.left_distrib_of_nonneg_of_ne_top hα_nonneg hα_ne_top,
              EReal.left_distrib_of_nonneg_of_ne_top hβ_nonneg hβ_ne_top]
            ac_rfl
      _ = (α : EReal) * (pointwiseAdd f g x : EReal) +
            (((1 - α : ℝ) : EReal) * (pointwiseAdd f g y : EReal)) := by
            simp [pointwiseAdd_apply]

/-- Precomposing a member of `Γ₀(K)` with a continuous affine map preserves
membership in `Γ₀(H)` when the map's range meets the effective domain. -/
theorem comp_continuousAffineMap_mem_gammaZero
    {K : Type v} [TopologicalSpace K] [AddCommGroup K] [Module ℝ K]
    (f : K → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(K))
    (A : H →ᴬ[ℝ] K) (hdom : (Set.range A ∩ effectiveDomain f).Nonempty) :
    f ∘ A ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨hf.1.comp A.continuous, ?_⟩
  have hmem (x : H) : x ∈ effectiveDomain (f ∘ A) ↔ A x ∈ effectiveDomain f :=
    mem_effective_domain_comp_iff (fun z ↦ (f z : EReal)) A x
  refine ⟨?_, subset_rfl, ?_⟩
  · rcases hdom with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, (hmem x).mpr hx⟩
  · intro x hx y hy α hα hα_lt_one
    have hmap : A (α • x + (1 - α) • y) = α • A x + (1 - α) • A y := by
      simpa only [AffineMap.lineMap_apply_module, ContinuousAffineMap.coe_toAffineMap,
        add_comm] using A.toAffineMap.apply_lineMap y x α
    simpa only [Function.comp_apply, hmap] using
      hf.2.ineq ((hmem x).mp hx) ((hmem y).mp hy) hα hα_lt_one

section ContinuousLinear

variable {X : Type u} {K : Type v}
variable [SeminormedAddCommGroup X] [NormedSpace ℝ X]
variable [SeminormedAddCommGroup K] [NormedSpace ℝ K]

/-- Precomposing a member of `Γ₀(K)` with a continuous linear map preserves
membership in `Γ₀(X)` when the map's range meets the effective domain. -/
-- Proof sketch: lower semicontinuity is preserved by composition with the continuous map `L`, and
-- Jensen convexity is preserved because `L` respects affine combinations.
theorem comp_continuousLinearMap_mem_gammaZero
    (g : K → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(K))
    (L : X →L[ℝ] K) (hdom : (Set.range L ∩ effectiveDomain g).Nonempty) :
    g ∘ L ∈ Γ₀(X) := by
  rw [mem_gammaZero_iff]
  refine ⟨?_, ?_⟩
  · -- Lower semicontinuity is stable under composition with the continuous linear map.
    change LowerSemicontinuous ((fun x : K ↦ (g x : EReal)) ∘ (L : X → K))
    exact hg.1.comp L.continuous
  · -- The effective domain is nonempty by the range-intersection hypothesis, and Jensen's
    -- inequality transports through linearity of `L`.
    refine ⟨effectiveDomain_comp_nonempty_of_range_inter_nonempty g L hdom, subset_rfl, ?_⟩
    intro x hx y hy α hα hα_lt_one
    have hx' : L x ∈ effectiveDomain g := by
      simpa [mem_effectiveDomain_iff] using hx
    have hy' : L y ∈ effectiveDomain g := by
      simpa [mem_effectiveDomain_iff] using hy
    simpa only [Function.comp, map_add, map_smul]
      using hg.2.ineq hx' hy' hα hα_lt_one

end ContinuousLinear

/-- The everywhere-finite lift of a continuous real function on `ℝ` belongs to `Γ₀(ℝ)`
if the lift is strictly convex. -/
theorem toERealIoi_mem_gammaZero_of_continuous
    {f : ℝ → ℝ} (hcont : Continuous f) (hstrict : StrictlyConvex f.toERealIoi) :
    f.toERealIoi ∈ Γ₀(ℝ) := by
  rw [mem_gammaZero_iff]
  constructor
  · -- Continuous real formulas remain lower semicontinuous after coercion to `EReal`.
    have hcoe : Continuous (fun x : ℝ ↦ (f.toERealIoi x : EReal)) := by
      simpa only [Function.toERealIoi_apply, Function.comp_def] using
        continuous_coe_real_ereal.comp hcont
    intro x y hy
    exact hcoe.continuousAt (Ioi_mem_nhds hy)
  · refine ⟨?_, subset_rfl, ?_⟩
    · rw [Function.effectiveDomain_toEReal]
      exact Set.univ_nonempty
    · intro x hx y hy a ha0 ha1
      by_cases hxy : x = y
      · -- For equal endpoints, Jensen's inequality is an equality after collapsing the barycenter.
        subst y
        have hcombo : a • x + (1 - a) • x = x := by
          calc
            a • x + (1 - a) • x = (a + (1 - a)) • x := by rw [add_smul]
            _ = x := by simp
        have ha_nonneg : 0 ≤ (a : EReal) := by
          exact_mod_cast ha0.le
        have hb_nonneg : 0 ≤ (1 - a : EReal) := by
          rw [← EReal.coe_one, ← EReal.coe_sub]
          exact_mod_cast (sub_nonneg.mpr ha1.le)
        have hsum : (a : EReal) + (1 - a : EReal) = 1 := by
          rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_add]
          congr 1
          ring
        have hweight :
            (a : EReal) * (f.toERealIoi x : EReal) + (1 - a : EReal) * (f.toERealIoi x : EReal) =
              (f.toERealIoi x : EReal) := by
          calc
            (a : EReal) * (f.toERealIoi x : EReal) + (1 - a : EReal) * (f.toERealIoi x : EReal)
                = ((a : EReal) + (1 - a : EReal)) * (f.toERealIoi x : EReal) := by
                    symm
                    exact EReal.right_distrib_of_nonneg ha_nonneg hb_nonneg
            _ = (f.toERealIoi x : EReal) := by rw [hsum, one_mul]
        calc
          (f.toERealIoi (a • x + (1 - a) • x) : EReal) = (f.toERealIoi x : EReal) := by
            simpa [Function.toERealIoi_apply] using congrArg (fun t : ℝ ↦ (((f t : ℝ) : EReal))) hcombo
          _ ≤ (a : EReal) * (f.toERealIoi x : EReal) + (1 - a : EReal) * (f.toERealIoi x : EReal) := by
            rw [hweight]
      · -- Distinct endpoints use the available strict Jensen inequality.
        exact le_of_lt (hstrict hx hy hxy ha0 ha1)

end ERealFunction
