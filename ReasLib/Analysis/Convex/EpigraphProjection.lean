/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
public import ReasLib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.Convex.Function
import all ReasLib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Metric projection onto an epigraph

The real-height epigraph of a proper lower semicontinuous convex function on a real Hilbert
space admits a unique nearest point in the product ℓ² metric. A height bound and a
variational inequality over the effective domain characterize this projection. Projecting
a point strictly below the graph at a base point in the domain gives graph contact and an
affine minorant whose slope comes from the horizontal displacement and the height gap.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

public section

open scoped InnerProductSpace

namespace ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real-height epigraph of a function in `Γ₀(H)` is Chebyshev in the `ℓ²` product
`H × ℝ` when `H` is complete. -/
theorem isChebyshev_epigraph_of_mem_gammaZero [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    @IsChebyshev (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ) (realEpigraph f.asEReal) := by
  have hnonempty : (realEpigraph f.asEReal).Nonempty := by
    rcases hf.2.nonempty with ⟨y, hy⟩
    refine ⟨(y, (f y : EReal).toReal), ?_⟩
    change (y, (f y : EReal).toReal) ∈ {z : H × ℝ | f.asEReal z.1 ≤ (z.2 : EReal)}
    rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (fun z _ ↦ ne_of_gt (f z).2)]
    exact ⟨hy, le_rfl⟩
  have hclosed : IsClosed (realEpigraph f.asEReal) :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph f.asEReal).mp hf.1
  exact @isChebyshev_of_nonempty_isClosed_convex (H × ℝ)
    (L2Prod.normedAddCommGroupToProd H ℝ) (L2Prod.innerProductSpaceToProd H ℝ)
    (L2Prod.completeSpaceToProd H ℝ) _ hnonempty hclosed
    (convex_epigraph_asEReal_of_mem_gammaZero hf)

/-- The inner product of two translated pairs in the `ℓ²` product is the sum of the
translated Hilbert inner product and the product of the translated real coordinates. -/
private theorem inner_sub_prod_eq {x y p : H} {ξ η π : ℝ} :
    @inner ℝ (H × ℝ) (L2Prod.innerProductSpaceToProd H ℝ).toInner
        ((y, η) - (p, π)) ((x, ξ) - (p, π)) =
      ⟪y - p, x - p⟫_ℝ + (η - π) * (ξ - π) := by
  change ⟪WithLp.toLp 2 (y - p, η - π), WithLp.toLp 2 (x - p, ξ - π)⟫_ℝ = _
  simp only [WithLp.prod_inner_apply, Real.inner_apply]

/-- For a function in `Γ₀(H)` on a complete real inner product space, `(p, π)` is the
`ℓ²` metric projection of `(x, ξ)` onto the real-height epigraph exactly when `π`
majorizes both `ξ` and `f p` and the variational inequality holds throughout the
effective domain. -/
theorem eq_epigraphProjection_iff [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x p : H} {ξ π : ℝ} :
    (p, π) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ) ↔
      max (ξ : EReal) (f p : EReal) ≤ (π : EReal) ∧
        ∀ y ∈ effectiveDomain f,
          ⟪y - p, x - p⟫_ℝ + ((f y : EReal).toReal - π) * (ξ - π) ≤ 0 := by
  let C := realEpigraph f.asEReal
  have hheight {y : H} {η : ℝ} :
      (y, η) ∈ C ↔ y ∈ effectiveDomain f ∧ (f y : EReal).toReal ≤ η := by
    change (y, η) ∈ {z : H × ℝ | f.asEReal z.1 ≤ (z.2 : EReal)} ↔ _
    rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (fun z _ ↦ ne_of_gt (f z).2)]
    rfl
  have hproj_iff :
      (p, π) =
          @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
            C (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ) ↔
        (p, π) ∈ C ∧ ∀ z ∈ C,
          @inner ℝ (H × ℝ) (L2Prod.innerProductSpaceToProd H ℝ).toInner
            (z - (p, π)) ((x, ξ) - (p, π)) ≤ 0 :=
    @eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos (H × ℝ)
      (L2Prod.normedAddCommGroupToProd H ℝ) (L2Prod.innerProductSpaceToProd H ℝ)
      C (isChebyshev_epigraph_of_mem_gammaZero hf) (convex_epigraph_asEReal_of_mem_gammaZero hf)
      (x, ξ) (p, π)
  rw [hproj_iff]
  constructor
  · rintro ⟨hpC, hproj_var⟩
    have hp_le : (f p : EReal) ≤ (π : EReal) := mem_realEpigraph.mp hpC
    -- Testing at the higher point forces the vertical displacement to be nonpositive.
    have hp_high : (p, π + 1) ∈ C :=
      mem_realEpigraph.mpr (hp_le.trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right zero_le_one)))
    have hraw := hproj_var (p, π + 1) hp_high
    rw [inner_sub_prod_eq] at hraw
    have hξ_sub_nonpos : ξ - π ≤ 0 := by simpa using hraw
    refine ⟨max_le (EReal.coe_le_coe_iff.mpr (sub_nonpos.mp hξ_sub_nonpos)) hp_le, ?_⟩
    intro y hy
    have hyC : (y, (f y : EReal).toReal) ∈ C := hheight.mpr ⟨hy, le_rfl⟩
    simpa only [inner_sub_prod_eq] using hproj_var (y, (f y : EReal).toReal) hyC
  · rintro ⟨hmax, hvar⟩
    have hp_mem : (p, π) ∈ C := mem_realEpigraph.mpr ((le_max_right _ _).trans hmax)
    have hξ_le : ξ ≤ π := EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hmax)
    refine ⟨hp_mem, ?_⟩
    rintro ⟨y, η⟩ hyη
    rcases hheight.mp hyη with ⟨hy, hfy_le_eta⟩
    -- Increasing the epigraph height decreases the scalar contribution because `ξ - π ≤ 0`.
    have hscalar :
        (η - π) * (ξ - π) ≤ ((f y : EReal).toReal - π) * (ξ - π) :=
      mul_le_mul_of_nonpos_right (sub_le_sub_right hfy_le_eta π) (sub_nonpos.mpr hξ_le)
    rw [inner_sub_prod_eq]
    exact (add_le_add_right hscalar ⟪y - p, x - p⟫_ℝ).trans (hvar y hy)

/-- A point in the real-height epigraph of a bottom-free function has its base in the
effective domain, and its height bounds the real value of the function there. -/
private lemma mem_effectiveDomain_and_toReal_le_of_mem_real_epigraph
    {X : Type*} {f : X → Set.Ioi (⊥ : EReal)} {y : X} {η : ℝ}
    (hyη : (y, η) ∈ realEpigraph f.asEReal) :
    y ∈ effectiveDomain f ∧ (f y : EReal).toReal ≤ η := by
  have hfy_le : (f y : EReal) ≤ (η : EReal) := mem_realEpigraph.mp hyη
  have hy : y ∈ effectiveDomain f :=
    mem_effectiveDomain_iff.mpr (lt_of_le_of_lt hfy_le (EReal.coe_lt_top η))
  have hfy_bot : (f y : EReal) ≠ ⊥ := ne_of_gt (f y).2
  refine ⟨hy, ?_⟩
  simpa using EReal.toReal_le_toReal hfy_le hfy_bot (EReal.coe_ne_top η)

/-- A point whose height lies strictly below the finite value of a bottom-free function
at its base does not belong to its real-height epigraph. -/
private lemma point_below_value_not_mem_real_epigraph
    {X : Type*} {f : X → Set.Ioi (⊥ : EReal)} {x : X} {ξ : ℝ}
    (hx : x ∈ effectiveDomain f) (hξ : ξ < (f x : EReal).toReal) :
    (x, ξ) ∉ realEpigraph f.asEReal := by
  intro hxξ
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := ne_of_gt (f x).2
  have hfx_le_ξ : (f x : EReal) ≤ (ξ : EReal) := mem_realEpigraph.mp hxξ
  have hcast : ((f x : EReal).toReal : EReal) ≤ (ξ : EReal) := by
    rwa [EReal.coe_toReal hx_top hx_bot]
  exact not_le_of_gt hξ (EReal.coe_le_coe_iff.mp hcast)

/-- For a function in `Γ₀(H)` on a complete real inner product space, the `ℓ²` projection of
`(x, ξ)` onto its real-height epigraph lies on the graph at a height strictly above `ξ`
when `x` is in the effective domain and `ξ` is strictly below the value at `x`. -/
theorem epigraphProjection_contact_of_below [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x p : H} {ξ π : ℝ}
    (hx : x ∈ effectiveDomain f) (hξ : ξ < (f x : EReal).toReal) :
    (p, π) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ) →
      ξ < (f p : EReal).toReal ∧ (f p : EReal).toReal = π := by
  intro hproj
  rcases (eq_epigraphProjection_iff hf).mp hproj with ⟨hmax, hvar⟩
  have hp_mem : (p, π) ∈ realEpigraph f.asEReal := by
    rw [hproj]
    exact @projectionPoint_mem (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
      (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ)
  rcases mem_effectiveDomain_and_toReal_le_of_mem_real_epigraph hp_mem with ⟨hp, hfp_le_pi⟩
  have hξ_le_pi : ξ ≤ π := EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hmax)
  have hscalar : ((f p : EReal).toReal - π) * (ξ - π) ≤ 0 := by
    -- Testing at the projected base point removes the inner product term.
    simpa using hvar p hp
  have hξ_lt_fp : ξ < (f p : EReal).toReal := by
    by_contra hnot
    have hfp_le_ξ : (f p : EReal).toReal ≤ ξ := not_lt.mp hnot
    have hsq_le :
        (ξ - π) * (ξ - π) ≤ ((f p : EReal).toReal - π) * (ξ - π) :=
      mul_le_mul_of_nonpos_right (sub_le_sub_right hfp_le_ξ π) (sub_nonpos.mpr hξ_le_pi)
    have hπ_eq_ξ : π = ξ := by
      have hsq_zero : (ξ - π) * (ξ - π) = 0 :=
        le_antisymm (hsq_le.trans hscalar) (mul_self_nonneg _)
      exact (sub_eq_zero.mp (mul_self_eq_zero.mp hsq_zero)).symm
    have hvarx : ⟪x - p, x - p⟫_ℝ ≤ 0 := by
      -- Once the heights agree, testing at the original base point removes the scalar term.
      have hvarx_raw := hvar x hx
      rw [hπ_eq_ξ, sub_self, mul_zero, add_zero] at hvarx_raw
      exact hvarx_raw
    have hinner_eq_zero : ⟪x - p, x - p⟫_ℝ = 0 :=
      le_antisymm hvarx real_inner_self_nonneg
    have hxp : x = p := sub_eq_zero.mp (inner_self_eq_zero.mp hinner_eq_zero)
    have hxξ_mem : (x, ξ) ∈ realEpigraph f.asEReal := by
      simpa [hxp, hπ_eq_ξ] using hp_mem
    exact point_below_value_not_mem_real_epigraph hx hξ hxξ_mem
  have hξ_lt_pi : ξ < π := hξ_lt_fp.trans_le hfp_le_pi
  have hfp_eq_pi : (f p : EReal).toReal = π := by
    -- If the function value were strictly below the projected height, both factors
    -- in the scalar term would be negative.
    by_contra hne
    have hfp_lt_pi : (f p : EReal).toReal < π := lt_of_le_of_ne hfp_le_pi hne
    exact (not_lt_of_ge hscalar) (mul_pos_of_neg_of_neg (sub_neg.mpr hfp_lt_pi) (sub_neg.mpr hξ_lt_pi))
  exact ⟨hξ_lt_fp, hfp_eq_pi⟩

/-- For a function in `Γ₀(H)` on a complete real inner product space, the `ℓ²` projection
onto its real-height epigraph satisfies the variational inequality obtained by testing
at the graph point above each point in the effective domain. -/
theorem epigraphProjection_variational_inequality [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x p : H} {ξ π : ℝ} :
    (p, π) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ) →
      ∀ y ∈ effectiveDomain f,
        ⟪y - p, x - p⟫_ℝ + ((f y : EReal).toReal - π) * (ξ - π) ≤ 0 := by
  intro hproj
  exact ((eq_epigraphProjection_iff hf).mp hproj).2

/-- Let `f ∈ Γ₀(H)` on a complete real inner product space. If `x` is in the effective
domain and `ξ` lies below the value at `x`, the `ℓ²` epigraph projection `(p, π)` of
`(x, ξ)` gives an affine lower bound on the effective domain. The bound is anchored
at the value at `p` and has slope `(π - ξ)⁻¹ • (x - p)`. -/
theorem affine_minorant_on_domain_of_epigraphProjection [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x p : H} {ξ π : ℝ}
    (hx : x ∈ effectiveDomain f) (hξ : ξ < (f x : EReal).toReal)
    (hproj :
      (p, π) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ)) :
    let u : H := (π - ξ)⁻¹ • (x - p)
    ∀ y ∈ effectiveDomain f,
      ((⟪y - p, u⟫_ℝ + (f p : EReal).toReal : ℝ) : EReal) ≤ (f y : EReal) := by
  obtain ⟨hξ_lt, hcontact⟩ := epigraphProjection_contact_of_below hf hx hξ hproj
  have hgap : 0 < π - ξ := sub_pos.mpr (hcontact ▸ hξ_lt)
  dsimp only
  intro y hy
  have hvar := epigraphProjection_variational_inequality hf hproj y hy
  have hdiv : ⟪y - p, x - p⟫_ℝ / (π - ξ) ≤ (f y : EReal).toReal - π := by
    apply (div_le_iff₀ hgap).2
    linarith
  have hreal :
      ⟪y - p, (π - ξ)⁻¹ • (x - p)⟫_ℝ + (f p : EReal).toReal ≤ (f y : EReal).toReal := by
    rw [real_inner_smul_right, hcontact, ← div_eq_inv_mul]
    exact le_sub_iff_add_le.mp hdiv
  have hfy_top : (f y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
  have hfy_bot : (f y : EReal) ≠ ⊥ := ne_of_gt (f y).2
  simpa only [EReal.coe_toReal hfy_top hfy_bot] using EReal.coe_le_coe hreal

/-- For a function in `Γ₀(H)` on a complete real inner product space, a point `(p, π)`
whose height equals the extended-real value at `p` and lies above `ξ` is the `ℓ²`
projection of `(x, ξ)` onto the real-height epigraph if the variational inequality holds
throughout the effective domain. -/
theorem eq_epigraphProjection_of_contact [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x p : H} {ξ π : ℝ}
    (hξp : ξ < (f p : EReal).toReal) (hπ : (f p : EReal) = (π : EReal))
    (hvar :
      ∀ y ∈ effectiveDomain f,
        ⟪y - p, x - p⟫_ℝ + ((f y : EReal).toReal - π) * (ξ - π) ≤ 0) :
    (p, π) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ) := by
  have hξ_lt_pi : ξ < π := by
    simpa [hπ] using hξp
  have hmax : max (ξ : EReal) (f p : EReal) ≤ (π : EReal) :=
    max_le (EReal.coe_le_coe_iff.mpr hξ_lt_pi.le) hπ.le
  exact (eq_epigraphProjection_iff hf).mpr ⟨hmax, hvar⟩

end ERealFunction
