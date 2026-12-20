/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability.Coordinate
public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReasLib.Analysis.Convex.Lipschitz
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Differentiability of extended-real convex functions

At a differentiability point of a convex function, the coordinate gradient
is the unique vector representing a subgradient by the dot product. For a
proper convex function, the directional derivative in a fixed direction
is upper semicontinuous on the interior of the effective domain.

On that interior, differentiability is equivalent to the existence of
finite two-sided partial derivatives in every coordinate. The differentiability
set and each coordinate partial-derivative existence set are `Gδ`. The
differentiability set is dense in the interior, the exceptional set there
has Lebesgue measure zero, and the gradient is continuous on the
differentiability set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 25.
-/

open Filter Set MeasureTheory
open scoped Topology

@[expose] public section

namespace ERealFunction

/-- A bilateral coordinate partial derivative has value `L` when both one-sided
limits of the extended-real difference quotient equal `L`. -/
def HasCoordinatePartialDerivativeAt {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) (j : Fin n) (L : EReal) : Prop :=
  Tendsto (directionalDifferenceQuotientAt f x (Pi.single j (1 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
  Tendsto (directionalDifferenceQuotientAt f x (Pi.single j (1 : ℝ))) (𝓝[<] (0 : ℝ)) (𝓝 L)

private theorem finite_at_interior {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) {x : Fin n → ℝ}
    (hx : x ∈ interior (_root_.effectiveDomain Set.univ f)) :
    f x ≠ ⊤ ∧ f x ≠ ⊥ :=
  ⟨mem_effectiveDomain_imp_ne_top (interior_subset hx), hf.2.2 x (mem_univ x)⟩

private theorem finiteInterior_eq {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) :
    interior (finite_domain f) = interior (_root_.effectiveDomain Set.univ f) := by
  rw [finite_domain_eq_effective_domain (fun x => hf.2.2 x (mem_univ x)),
    effectiveDomain_univ_eq_effective_domain]

private theorem upper_eq_directional {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ} (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (d : Fin n → ℝ) :
    upperDirectionalDerivativeAt f x d = directional_derivative f x d :=
  (directional_derivative_eq_of_has_directional_derivative_at
    ((convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx).1 d).2.1).symm

private theorem subgradientPreimage_eq_singleton {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ} (hdiff : CoordinateDifferentiableAt f x) :
    (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x = {coordinateGradientAt hdiff} := by
  have hc := (convexFunctionOn_univ_iff_is_convex_function f).mp hf
  have hx := coordinateDifferentiableAt_iff_is_differentiable_at.mp hdiff |>.1
  have hderiv := hdiff.hasCoordinateGradientAt.hasFDerivAt (Classical.choose_spec hdiff).2
  have hdir (d : Fin n → ℝ) :
      directional_derivative f x d = ((coordinateGradientAt hdiff ⬝ᵥ d : ℝ) : EReal) := by
    rw [directional_derivative_eq_of_mem_interior_of_hasFDerivAt hx hderiv,
      dotProductStrongDual_apply]
  rw [subgradientInequalitySet_eq_subdifferential (interior_subset hx).1]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, ?_⟩
  · apply dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain hc hx
    intro d
    rw [hdir, EReal.toReal_coe, dotProductEquiv_apply_apply]
  · intro u hu
    apply (dotProductEquiv ℝ (Fin n)).injective
    apply LinearMap.ext
    intro d
    have hu' : dotProductEquiv ℝ (Fin n) u ∈ subdifferential f x := hu
    have hpos := subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      (d := d) hc hx hu'
    have hneg := subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      (d := -d) hc hx hu'
    rw [hdir, dotProductEquiv_apply_apply, EReal.coe_le_coe_iff] at hpos hneg
    simp only [dotProductEquiv_apply_apply]
    exact le_antisymm hpos (by simpa only [dotProduct_neg, neg_le_neg_iff] using hneg)

/-- The gradient of a convex function at a differentiability point gives a supporting slope
via the dot product. -/
theorem coordinateGradient_mem_subgradientPreimage {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ} (hdiff : CoordinateDifferentiableAt f x) :
    coordinateGradientAt hdiff ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x := by
  rw [subgradientPreimage_eq_singleton hf hdiff]
  exact mem_singleton _

/-- Every coordinate vector representing a supporting slope equals the gradient at a
differentiability point of a convex function. -/
theorem eq_coordinateGradient_of_mem_subgradientPreimage {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ} (hdiff : CoordinateDifferentiableAt f x)
    {u : Fin n → ℝ}
    (hu : u ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) :
    u = coordinateGradientAt hdiff := by
  rwa [subgradientPreimage_eq_singleton hf hdiff, mem_singleton_iff] at hu

private theorem continuousOn_toReal {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) :
    ContinuousOn (fun x => (f x).toReal) (interior (_root_.effectiveDomain Set.univ f)) := by
  rw [effectiveDomain_univ_eq_effective_domain]
  exact (convex_function_toReal_locallyLipschitzOn_interior f
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf.1)
    (fun x _ => hf.2.2 x (mem_univ x))).continuousOn

/-- For a proper convex function, the upper directional derivative in a fixed direction
is upper semicontinuous on the interior of the effective domain. -/
theorem upperSemicontinuousOn_directionalDerivative {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) (d : Fin n → ℝ) :
    UpperSemicontinuousOn (fun x => upperDirectionalDerivativeAt f x d)
      (interior (_root_.effectiveDomain Set.univ f)) := by
  let U := interior (_root_.effectiveDomain Set.univ f)
  have hconv : ConvexFunction f := hproper.1
  intro x hx b hb
  have hins (z : Fin n → ℝ) (hz : z ∈ U) :=
    ((convex_directionalDerivative_monotone_exists_and_sublinear f hconv z
      (finite_at_interior hproper hz)).1 d).2.2
  have hlim := ((convex_directionalDerivative_monotone_exists_and_sublinear f hconv x
    (finite_at_interior hproper hx)).1 d).2.1
  have hshort : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ U := by
    have h : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
      simpa using (show ContinuousAt (fun t : ℝ => x + t • d) 0 by fun_prop).tendsto
    exact (h.mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds hx)
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, htU, htb⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ∈ Ioi (0 : ℝ) ∧ x + t • d ∈ U ∧ directionalDifferenceQuotientAt f x d t < b from
    (hpositive.and (hshort.and (hlim.eventually (gt_mem_nhds hb))))).exists
  have hshift : Continuous (fun z : Fin n → ℝ => z + t • d) := by fun_prop
  have hbase : ∀ᶠ z in 𝓝[U] x, z ∈ U := self_mem_nhdsWithin
  have hend : ∀ᶠ z in 𝓝[U] x, z + t • d ∈ U :=
    ((hshift.tendsto x).eventually (isOpen_interior.mem_nhds htU)).filter_mono nhdsWithin_le_nhds
  have hnear := hbase.and hend
  let q : (Fin n → ℝ) → ℝ := fun z => ((f (z + t • d)).toReal - (f z).toReal) / t
  have hquot (z : Fin n → ℝ) (hz : z ∈ U) (hz' : z + t • d ∈ U) :
      directionalDifferenceQuotientAt f z d t = (q z : EReal) := by
    obtain ⟨hzt, hzb⟩ := finite_at_interior hproper hz
    obtain ⟨hzt', hzb'⟩ := finite_at_interior hproper hz'
    change (f (z + t • d) - f z) / (t : EReal) = _
    rw [show (q z : EReal) =
      (((f (z + t • d)).toReal : EReal) - ((f z).toReal : EReal)) / (t : EReal) by
        simp only [q, EReal.coe_div, EReal.coe_sub]]
    rw [EReal.coe_toReal hzt hzb, EReal.coe_toReal hzt' hzb']
  have hc := continuousOn_toReal hproper
  have hcshift : ContinuousAt (fun z => (f (z + t • d)).toReal) x :=
    ContinuousAt.comp' (f := fun z => z + t • d) (g := fun z => (f z).toReal)
      ((hc _ htU).continuousAt (isOpen_interior.mem_nhds htU)) hshift.continuousAt
  have hqc : ContinuousAt q x :=
    (hcshift.sub ((hc _ hx).continuousAt (isOpen_interior.mem_nhds hx))).div_const t
  rw [hquot x hx htU] at htb
  have hqnear : ∀ᶠ z in 𝓝[U] x, (q z : EReal) < b :=
    (continuous_coe_real_ereal.continuousAt.comp hqc).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds htb)
  filter_upwards [hnear, hqnear] with z hz hzb
  have hlt : directionalDifferenceQuotientAt f z d t < b := by rwa [hquot z hz.1 hz.2]
  refine lt_of_le_of_lt ?_ hlt
  rw [hins z hz.1]
  exact sInf_le ⟨t, ht, rfl⟩

private theorem upper_eq_dot_of_coordinateDifferentiableAt {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf : ConvexFunction f) {x : Fin n → ℝ}
    (h : CoordinateDifferentiableAt f x) (d : Fin n → ℝ) :
    upperDirectionalDerivativeAt f x d = ((coordinateGradientAt h ⬝ᵥ d : ℝ) : EReal) := by
  have hgrad := h.hasCoordinateGradientAt
  rw [upper_eq_directional hf ⟨hgrad.1, hgrad.2.1⟩,
    directional_derivative_eq_of_mem_interior_of_hasFDerivAt
      (coordinateDifferentiableAt_iff_is_differentiable_at.mp h).1
      (hgrad.hasFDerivAt (Classical.choose_spec h).2), dotProductStrongDual_apply]

/-- The coordinate gradient of a proper convex function is continuous on the subtype
of its differentiability points in the interior of its effective domain. -/
theorem continuous_gradient_on_differentiabilitySet {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) :
    let U := interior (_root_.effectiveDomain Set.univ f)
    let D := {x | x ∈ U ∧ CoordinateDifferentiableAt f x}
    Continuous (fun x : D => coordinateGradientAt x.2.2) := by
  intro U D
  apply continuous_pi
  intro j
  let e : Fin n → ℝ := Pi.single j 1
  have hup (d : Fin n → ℝ) : UpperSemicontinuous
      (fun x : D => upperDirectionalDerivativeAt f x.1 d) := by
    have h := (upperSemicontinuousOn_directionalDerivative f hproper d).comp
      continuous_subtype_val.continuousOn (show MapsTo Subtype.val (univ : Set D) U from
        fun x _ => x.2.1)
    exact upperSemicontinuousOn_univ_iff.mp h
  have hpos (x : D) :
      upperDirectionalDerivativeAt f x.1 e = (coordinateGradientAt x.2.2 j : EReal) := by
    rw [upper_eq_dot_of_coordinateDifferentiableAt hproper.1 x.2.2]
    simp [e]
  have hneg (x : D) :
      upperDirectionalDerivativeAt f x.1 (-e) = ((-coordinateGradientAt x.2.2 j : ℝ) : EReal) := by
    rw [upper_eq_dot_of_coordinateDifferentiableAt hproper.1 x.2.2]
    simp [e, dotProduct_neg]
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hb' : upperDirectionalDerivativeAt f x.1 (-e) < ((-b : ℝ) : EReal) := by
      rw [hneg, EReal.coe_lt_coe_iff]
      exact neg_lt_neg hb
    filter_upwards [(hup (-e) x) _ hb'] with z hz
    rw [hneg, EReal.coe_lt_coe_iff] at hz
    exact neg_lt_neg_iff.mp hz
  · intro b hb
    have hb' : upperDirectionalDerivativeAt f x.1 e < (b : EReal) := by
      rw [hpos, EReal.coe_lt_coe_iff]
      exact hb
    filter_upwards [(hup e x) _ hb'] with z hz
    rwa [hpos, EReal.coe_lt_coe_iff] at hz

private theorem ae_coordinateDifferentiableAt {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) :
    ∀ᵐ x ∂volume, x ∈ interior (_root_.effectiveDomain Set.univ f) →
      CoordinateDifferentiableAt f x := by
  classical
  let U := interior (_root_.effectiveDomain Set.univ f)
  let g := fun x => (f x).toReal
  have hball (x : U) : ∃ r > 0, ∃ L : NNReal,
      Metric.ball x.1 r ⊆ U ∧ LipschitzOnWith L g (Metric.ball x.1 r) := by
    obtain ⟨r, hr, L, hsub, hL⟩ := exists_closedBall_lipschitzOnWith_toReal_of_mem_interior
      f x.1 ((convexFunctionOn_univ_iff_is_convex_function f).mp hf.1)
      (fun x _ => hf.2.2 x (mem_univ x))
      (by simpa only [U, effectiveDomain_univ_eq_effective_domain] using x.2)
    have hsub' : Metric.ball x.1 r ⊆ Metric.closedBall x.1 r := Metric.ball_subset_closedBall
    exact ⟨r, hr, L, hsub'.trans (by simpa only [U, effectiveDomain_univ_eq_effective_domain]
      using hsub), hL.mono hsub'⟩
  choose r hr L hsub hL using hball
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball x.1 (r x)) (fun _ => Metric.isOpen_ball)
  have hAE : ∀ᵐ z ∂volume, ∀ x ∈ T, z ∈ Metric.ball x.1 (r x) →
      DifferentiableAt ℝ g z := by
    apply (ae_ball_iff hT).2
    intro x _
    filter_upwards [(hL x).ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzx
    exact (hz hzx).differentiableAt (Metric.isOpen_ball.mem_nhds hzx)
  filter_upwards [hAE] with z hz hzU
  have hzCover : z ∈ ⋃ x ∈ T, Metric.ball x.1 (r x) := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨⟨z, hzU⟩, Metric.mem_ball_self (hr ⟨z, hzU⟩)⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp hzCover
  obtain ⟨hxT, hzx⟩ := mem_iUnion.mp hx
  exact coordinateDifferentiableAt_iff_is_differentiable_at.mpr
    ⟨by rwa [finiteInterior_eq hf], hz x hxT hzx⟩

/-- The differentiability locus of a proper convex function is dense in the interior
of its effective domain. Its complement in that interior is Lebesgue null, and its
coordinate gradient is continuous on the locus. -/
theorem differentiabilitySet_dense_null_and_continuous_gradient {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hproper : ProperConvexFunctionOn Set.univ f) :
    let U := interior (_root_.effectiveDomain Set.univ f)
    let D := {x | x ∈ U ∧ CoordinateDifferentiableAt f x}
    U ⊆ closure D ∧ volume (U \ D) = 0 ∧
      Continuous (fun x : D => coordinateGradientAt x.2.2) := by
  classical
  intro U D
  have hAE := ae_coordinateDifferentiableAt f hproper
  refine ⟨?_, ?_, continuous_gradient_on_differentiabilitySet f hproper⟩
  · intro x hx
    have hd := volume.dense_of_ae hAE
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨y, hy, hyVU⟩ := hd.inter_nhds_nonempty (inter_mem hV (isOpen_interior.mem_nhds hx))
    exact ⟨y, hyVU.1, hyVU.2, hy hyVU.2⟩
  · have hn : ∀ᵐ x ∂volume, x ∉ U \ D := by
      filter_upwards [hAE] with x hx
      exact fun h => h.2 ⟨h.1, hx h.1⟩
    simpa only [not_not, setOf_mem_eq] using ae_iff.mp hn

private theorem basisValues_of_coordinatePartial {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ} (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (j : Fin n) (L : ℝ) (h : HasCoordinatePartialDerivativeAt f x j (L : EReal)) :
    upperDirectionalDerivativeAt f x (Pi.single j 1) = (L : EReal) ∧
      upperDirectionalDerivativeAt f x (-Pi.single j 1) = ((-L : ℝ) : EReal) := by
  let e : Fin n → ℝ := Pi.single j 1
  have hc := (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx).1
  obtain ⟨M, hright, hneg⟩ :=
    (bilateralDirectionalDerivative_iff_exists_neg_direction f x e hx).2.mp ⟨L, h.1, h.2⟩
  have hM : M = (L : EReal) := tendsto_nhds_unique hright h.1
  rw [hM] at hneg
  exact ⟨tendsto_nhds_unique (hc e).2.1 h.1, by
    simpa using (tendsto_nhds_unique (hc (-e)).2.1 hneg)⟩

/-- On the effective-domain interior of a proper convex function, differentiability is
equivalent to existence of finite bilateral partial derivatives in all coordinates. -/
theorem coordinateDifferentiabilitySet_eq_iInter {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) :
    let U := interior (_root_.effectiveDomain Set.univ f)
    {x | x ∈ U ∧ CoordinateDifferentiableAt f x} =
      ⋂ j : Fin n, {x | x ∈ U ∧ ∃ L : ℝ, HasCoordinatePartialDerivativeAt f x j (L : EReal)} := by
  intro U
  have hc := (convexFunctionOn_univ_iff_is_convex_function f).mp hproper.1
  ext x
  rw [mem_iInter]
  constructor
  · rintro ⟨hx, hd⟩ j
    let e : Fin n → ℝ := Pi.single j 1
    let L := coordinateGradientAt hd j
    have hp := upper_eq_dot_of_coordinateDifferentiableAt hproper.1 hd e
    have hn := upper_eq_dot_of_coordinateDifferentiableAt hproper.1 hd (-e)
    have hp' : upperDirectionalDerivativeAt f x e = (L : EReal) := by
      simpa [L, e, dotProduct_single_one] using hp
    have hn' : upperDirectionalDerivativeAt f x (-e) = ((-L : ℝ) : EReal) := by
      simpa [L, e, dotProduct_neg, dotProduct_single_one] using hn
    have hfin := finite_at_interior hproper hx
    have hlim := (convex_directionalDerivative_monotone_exists_and_sublinear f hproper.1 x hfin).1
    refine ⟨hx, L, ?_, ?_⟩
    · simpa only [hp'] using (hlim e).2.1
    · have hneg : Tendsto (directionalDifferenceQuotientAt f x (-e))
          (𝓝[>] (0 : ℝ)) (𝓝 ((-L : ℝ) : EReal)) := hn' ▸ (hlim (-e)).2.1
      simpa using (bilateralDirectionalDerivative_iff_exists_neg_direction f x e hfin).1
        ((-L : ℝ) : EReal) hneg
  · intro hall
    cases n with
    | zero =>
        have hdom := properConvexFunctionOn_effectiveDomain_nonempty hproper
        obtain ⟨z, hz⟩ := hdom
        have huniv : _root_.effectiveDomain Set.univ f = univ := by
          ext y
          rw [Subsingleton.elim y z]
          simp [hz]
        have hx : x ∈ U := by simp [U, huniv]
        refine ⟨hx, coordinateDifferentiableAt_iff_is_differentiable_at.mpr ⟨?_, ?_⟩⟩
        · rwa [finiteInterior_eq hproper]
        · have heq : (fun y => (f y).toReal) = fun _ => (f x).toReal :=
            funext fun y => congrArg (fun z => (f z).toReal) (Subsingleton.elim y x)
          rw [heq]
          exact differentiableAt_const _
    | succ n =>
        have hx := (hall 0).1
        have hfin := finite_at_interior hproper hx
        have hxf : x ∈ interior (finite_domain f) := by rwa [finiteInterior_eq hproper]
        have hunique : (strongDualSubdifferential f x).Subsingleton := by
          intro g hg k hk
          ext d
          rw [g.apply_eq_dotProduct_single, k.apply_eq_dotProduct_single]
          congr 1
          funext j
          obtain ⟨L, hL⟩ := (hall j).2
          obtain ⟨hp, hn⟩ := basisValues_of_coordinatePartial hproper.1 hfin j L hL
          have hbound (u : StrongDual ℝ (Fin (n+1) → ℝ))
              (hu : u ∈ strongDualSubdifferential f x) : u (Pi.single j 1) = L := by
            have hpos := subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
              (d := Pi.single j 1) hc hxf hu
            have hneg := subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
              (d := -Pi.single j 1) hc hxf hu
            rw [← upper_eq_directional hproper.1 hfin, hp, EReal.coe_le_coe_iff] at hpos
            rw [← upper_eq_directional hproper.1 hfin, hn, EReal.coe_le_coe_iff] at hneg
            exact le_antisymm hpos (by simpa using hneg)
          exact (hbound g hg).trans (hbound k hk).symm
        obtain ⟨g, _, hg⟩ :=
          exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton f x hc hxf hunique
        exact ⟨hx, coordinateDifferentiableAt_iff_is_differentiable_at.mpr
          ⟨hxf, (hasFDerivAt_toReal_of_directionalDerivativeEq_apply f x hc hxf hg).differentiableAt⟩⟩

/-- At interior-domain points, every fixed-direction upper
directional derivative avoids `⊥` as well as `⊤`. -/
private lemma directionalDerivative_ne_bot_of_mem_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {x : Fin n → Real}
    (hxU : x ∈ interior (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊥ : EReal) := by
  have hf : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite :
      f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) :=
    finite_at_interior
      (f := f) hproper hxU
  have hDirTop :
      ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) :=
    ERealConvex.directional_ne_top_of_mem_interior
      (f := f) hproper x hxU
  have hsymm :
      ∀ y : Fin n → Real,
        -(upperDirectionalDerivativeAt f x (-y)) ≤ upperDirectionalDerivativeAt f x y :=
    (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite).2.2.2.2
  intro y hyBot
  have htop : (⊤ : EReal) ≤ upperDirectionalDerivativeAt f x (-y) := by
    -- If `f'(x; y)` were `⊥`, the basic convex symmetry inequality would force
    -- `f'(x; -y) = ⊤`, contradicting interior finiteness.
    simpa [hyBot] using hsymm (-y)
  exact hDirTop (-y) (top_le_iff.mp htop)

/-- The coordinate-partial existence set is exactly the zero set of
the sum of the two opposite-direction upper directional derivatives. -/
private lemma coordinatePartialSet_eq_directionalZeroSet
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    let U : Set (Fin n → Real) := interior (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    let Dj : Fin n → Set (Fin n → Real) :=
      fun j => {x | x ∈ U ∧ ∃ L : Real, HasCoordinatePartialDerivativeAt f x j (L : EReal)}
    ∀ j : Fin n,
      Dj j =
        {x |
          x ∈ U ∧
            upperDirectionalDerivativeAt f x (Pi.single j (1 : Real)) +
              upperDirectionalDerivativeAt f x (-Pi.single j (1 : Real)) = 0} := by
  intro U Dj j
  let e : Fin n → Real := Pi.single j (1 : Real)
  ext x
  constructor
  · rintro ⟨hxU, L, hpartial⟩
    have hf : ConvexFunction f := by
      simpa [ConvexFunction] using hproper.1
    have hxFinite :
        f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) :=
      finite_at_interior
        (f := f) hproper hxU
    rcases basisValues_of_coordinatePartial hf hxFinite j L hpartial with
      ⟨hpos, hneg⟩
    refine ⟨hxU, ?_⟩
    -- A genuine bilateral coordinate derivative forces the two opposite one-sided derivatives to
    -- be exact negatives of one another.
    calc
      upperDirectionalDerivativeAt f x e + upperDirectionalDerivativeAt f x (-e)
          = (L : EReal) + (((-L : Real) : Real) : EReal) := by
            rw [hpos, hneg]
      _ = 0 := by
            rw [← EReal.coe_add]
            norm_num
  · rintro ⟨hxU, hzero⟩
    have hf : ConvexFunction f := by
      simpa [ConvexFunction] using hproper.1
    have hxFinite :
        f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) :=
      finite_at_interior
        (f := f) hproper hxU
    have hDirTop :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) :=
      ERealConvex.directional_ne_top_of_mem_interior
        (f := f) hproper x hxU
    have hDirBot :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊥ : EReal) :=
      directionalDerivative_ne_bot_of_mem_interior
        (f := f) hproper hxU
    lift upperDirectionalDerivativeAt f x e to Real using ⟨hDirTop e, hDirBot e⟩ with r hr
    lift upperDirectionalDerivativeAt f x (-e) to Real using ⟨hDirTop (-e), hDirBot (-e)⟩ with s hs
    have hsumReal : r + s = 0 := by
      -- The zero-set condition is now a real identity because both directional derivatives are
      -- finite at interior-domain points.
      apply EReal.coe_eq_zero.mp
      simpa [e, hr, hs] using hzero
    have hsEq : s = -r := by
      linarith
    have hright :
        Filter.Tendsto (directionalDifferenceQuotientAt f x e)
          (𝓝[>] (0 : Real)) (𝓝 (r : EReal)) := by
      -- The right derivative along `e_j` is always the upper directional derivative.
      simpa [hr] using
        (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite).1 e |>.2.1
    have hrightNeg :
        Filter.Tendsto (directionalDifferenceQuotientAt f x (-e))
          (𝓝[>] (0 : Real)) (𝓝 (s : EReal)) := by
      -- The opposite right derivative is the upper directional derivative in direction `-e_j`.
      simpa [hs] using
        (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite).1 (-e) |>.2.1
    have hleft :
        Filter.Tendsto (directionalDifferenceQuotientAt f x e)
          (𝓝[<] (0 : Real)) (𝓝 (r : EReal)) := by
      -- Rewriting the left quotient along `e_j` through the right quotient along `-e_j`
      -- recovers the same real value because `r + s = 0`.
      have hleftRaw :
          Filter.Tendsto (directionalDifferenceQuotientAt f x e)
            (𝓝[<] (0 : Real)) (𝓝 (-(s : EReal))) :=
        (bilateralDirectionalDerivative_iff_exists_neg_direction f x e hxFinite).1 (s : EReal) hrightNeg
      simpa [hsEq] using hleftRaw
    refine ⟨hxU, r, ?_⟩
    -- Combining the right and left limits gives the ordinary two-sided coordinate derivative.
    change
      Filter.Tendsto (directionalDifferenceQuotientAt f x (Pi.single j (1 : Real)))
          (𝓝[>] (0 : Real)) (𝓝 (r : EReal)) ∧
        Filter.Tendsto (directionalDifferenceQuotientAt f x (Pi.single j (1 : Real)))
          (𝓝[<] (0 : Real)) (𝓝 (r : EReal))
    simpa [e] using And.intro hright hleft

/-- The zero set of a nonnegative upper-semicontinuous `EReal`-valued
function on an open set is `Gδ`. -/
private lemma isGδ_zeroSet_of_nonneg_upperSemicontinuousOn
    {n : Nat} {U : Set (Fin n → Real)} {k : (Fin n → Real) → EReal}
    (hUopen : IsOpen U) (husc : UpperSemicontinuousOn k U)
    (hnonneg : ∀ x ∈ U, (0 : EReal) ≤ k x) :
    IsGδ {x | x ∈ U ∧ k x = 0} := by
  let V : ℕ → Set (Fin n → Real) :=
    fun m => U ∩ k ⁻¹' Set.Iio ((((1 : Real) / (m + 1 : Real) : Real) : EReal))
  have hVopen : ∀ m : ℕ, IsOpen (V m) := by
    intro m
    rcases (upperSemicontinuousOn_iff_preimage_Iio (f := k) (s := U)).1 husc
        ((((1 : Real) / (m + 1 : Real) : Real) : EReal)) with
      ⟨u, huOpen, hEq⟩
    -- Upper semicontinuity makes each small positive sublevel open inside `U`.
    dsimp [V]
    rw [hEq]
    exact hUopen.inter huOpen
  have hEq :
      {x | x ∈ U ∧ k x = 0} = ⋂ m : ℕ, V m := by
    ext x
    constructor
    · rintro ⟨hxU, hxZero⟩
      refine Set.mem_iInter.2 ?_
      intro m
      refine ⟨hxU, ?_⟩
      -- A zero value lies below every positive threshold `1 / (m + 1)`.
      simpa [hxZero] using
        (show (0 : EReal) <
            ((((1 : Real) / (m + 1 : Real) : Real) : Real) : EReal) by
          exact_mod_cast one_div_pos.mpr (show (0 : Real) < (m + 1 : Real) by positivity))
    · intro hxAll
      have hx0 : x ∈ V 0 := Set.mem_iInter.1 hxAll 0
      have hxU : x ∈ U := hx0.1
      have hkNonneg : (0 : EReal) ≤ k x := hnonneg x hxU
      by_cases hkZero : k x = 0
      · exact ⟨hxU, hkZero⟩
      · have hkLtOne : k x < (1 : EReal) := by
          simpa [V] using hx0.2
        have hkNeTop : k x ≠ (⊤ : EReal) := ne_top_of_lt hkLtOne
        have hkNeBot : k x ≠ (⊥ : EReal) := by
          have hbot : (⊥ : EReal) < k x := by
            exact lt_of_lt_of_le (EReal.bot_lt_coe (0 : Real)) hkNonneg
          exact ne_of_gt hbot
        lift k x to Real using ⟨hkNeTop, hkNeBot⟩ with r hr
        have hrNonneg : 0 ≤ r := by
          exact EReal.coe_le_coe_iff.mp (by simpa [hr] using hkNonneg)
        have hrPos : 0 < r := by
          have hrNeZero : r ≠ 0 := by
            intro hrZero
            exact hkZero (by simp [hr, hrZero])
          exact lt_of_le_of_ne hrNonneg (Ne.symm hrNeZero)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrPos
        have hxm : x ∈ V m := Set.mem_iInter.1 hxAll m
        have hkSmall : (r : EReal) <
            ((((1 : Real) / (m + 1 : Real) : Real) : Real) : EReal) := by
          simpa [V, hr] using hxm.2
        have hkSmallReal : r < (1 : Real) / (m + 1 : Real) :=
          EReal.coe_lt_coe_iff.mp hkSmall
        exact False.elim ((not_lt_of_gt hm) hkSmallReal)
  -- Express the zero set as a countable intersection of open positive sublevel sets.
  rw [hEq]
  exact IsGδ.iInter fun m => (hVopen m).isGδ

/-- Each coordinate-partial existence set is `Gδ`. -/
private lemma isGδ_coordinatePartialSet
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    let U : Set (Fin n → Real) := interior (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    let Dj : Fin n → Set (Fin n → Real) :=
      fun j => {x | x ∈ U ∧ ∃ L : Real, HasCoordinatePartialDerivativeAt f x j (L : EReal)}
    ∀ j : Fin n, IsGδ (Dj j) := by
  intro U Dj j
  let e : Fin n → Real := Pi.single j (1 : Real)
  let k : (Fin n → Real) → EReal :=
    fun x => upperDirectionalDerivativeAt f x e + upperDirectionalDerivativeAt f x (-e)
  have hDjEq :
      Dj j = {x | x ∈ U ∧ k x = 0} := by
    -- The per-coordinate set is the zero set of the opposite-direction derivative sum.
    simpa [Dj, U, e, k] using
      (coordinatePartialSet_eq_directionalZeroSet
        (f := f) hproper) j
  have hkUSC :
      UpperSemicontinuousOn k U := by
    have hUSCPos :
        UpperSemicontinuousOn (fun x => upperDirectionalDerivativeAt f x e) U := by
      simpa [U, e] using
        (upperSemicontinuousOn_directionalDerivative
          (f := f) hproper) e
    have hUSCNeg :
        UpperSemicontinuousOn (fun x => upperDirectionalDerivativeAt f x (-e)) U := by
      simpa [U, e] using
        (upperSemicontinuousOn_directionalDerivative
          (f := f) hproper) (-e)
    -- Addition is continuous at the interior-domain values because those directional derivatives
    -- are finite from both sides.
    refine hUSCPos.add' hUSCNeg ?_
    intro x hxU
    have hDirTop :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) :=
      ERealConvex.directional_ne_top_of_mem_interior
        (f := f) hproper x hxU
    have hDirBot :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊥ : EReal) :=
      directionalDerivative_ne_bot_of_mem_interior
        (f := f) hproper hxU
    exact EReal.continuousAt_add (Or.inl (hDirTop e)) (Or.inl (hDirBot e))
  have hkNonneg :
      ∀ x ∈ U, (0 : EReal) ≤ k x := by
    intro x hxU
    have hf : ConvexFunction f := by
      simpa [ConvexFunction] using hproper.1
    have hxFinite :
        f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) :=
      finite_at_interior
        (f := f) hproper hxU
    have hsymm :
        ∀ y : Fin n → Real,
          -(upperDirectionalDerivativeAt f x (-y)) ≤ upperDirectionalDerivativeAt f x y :=
      (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite).2.2.2.2
    have hDirTop :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) :=
      ERealConvex.directional_ne_top_of_mem_interior
        (f := f) hproper x hxU
    have hDirBot :
        ∀ y : Fin n → Real, upperDirectionalDerivativeAt f x y ≠ (⊥ : EReal) :=
      directionalDerivative_ne_bot_of_mem_interior
        (f := f) hproper hxU
    lift upperDirectionalDerivativeAt f x e to Real using ⟨hDirTop e, hDirBot e⟩ with r hr
    lift upperDirectionalDerivativeAt f x (-e) to Real using ⟨hDirTop (-e), hDirBot (-e)⟩ with s hs
    have hsumRealNonneg : 0 ≤ r + s := by
      have hineqReal : -s ≤ r := by
        exact EReal.coe_le_coe_iff.mp (by simpa [hr, hs] using hsymm e)
      linarith
    -- The convex one-dimensional symmetry inequality is exactly the nonnegativity of the sum.
    simpa [k, e, hr, hs, EReal.coe_add] using
      (show ((0 : Real) : EReal) ≤ ((r + s : Real) : EReal) by
        exact_mod_cast hsumRealNonneg)
  -- Apply the generic zero-set private lemma to the nonnegative upper-semicontinuous sum.
  rw [hDjEq]
  exact
    isGδ_zeroSet_of_nonneg_upperSemicontinuousOn
      isOpen_interior hkUSC hkNonneg

/-- For a proper convex function `f` on `ℝ^n`, the set
`D = {x ∈ int (dom f) | f is differentiable at x}` is a `G_δ` set. Moreover, if
`D_j = {x ∈ int (dom f) | the ordinary two-sided partial derivative ∂f(x) / ∂ξ_j exists}`,
then `D = ⋂ j, D_j`, and each `D_j` is a `G_δ` set. -/
theorem differentiabilitySet_isGδ_and_coordinatePartials
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    let U : Set (Fin n → Real) := interior (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    let D : Set (Fin n → Real) := {x | x ∈ U ∧ CoordinateDifferentiableAt f x}
    let Dj : Fin n → Set (Fin n → Real) :=
      fun j => {x | x ∈ U ∧ ∃ L : Real, HasCoordinatePartialDerivativeAt f x j (L : EReal)}
    IsGδ D ∧
      (D = ⋂ j, Dj j) ∧
      (∀ j, IsGδ (Dj j)) := by
  intro U D Dj
  have hD_eq :
      D = ⋂ j, Dj j := by
    simpa [U, D, Dj] using
      coordinateDifferentiabilitySet_eq_iInter
        (f := f) hproper
  have hDjGδ : ∀ j : Fin n, IsGδ (Dj j) := by
    -- Each coordinate set is a `Gδ` zero set of a nonnegative upper-semicontinuous function.
    simpa [U, Dj] using
      isGδ_coordinatePartialSet
        (f := f) hproper
  have hDGδ : IsGδ D := by
    -- A countable intersection of `Gδ` sets is again `Gδ`; here the index type is finite.
    rw [hD_eq]
    exact IsGδ.iInter hDjGδ
  exact ⟨hDGδ, hD_eq, hDjGδ⟩

end ERealFunction
