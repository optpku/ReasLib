/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Power
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.Curves
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Monomial level charts for the Kurdyka–Łojasiewicz inequality

A monomial level chart writes a positive objective gap as a monomial in
positive coordinates times a factor bounded away from zero. Bounds on
coordinate derivatives give a power bound on the norms of Fréchet
subgradients. A finite cover of the small positive levels by these charts
yields a power desingularizer at a point with nonempty limiting
subdifferential.

The module also transports charts through level-preserving maps and uses
power changes of coordinates to turn smooth finite-feature level images
into charts with bounded coordinate derivatives.
-/

public section

open scoped BigOperators Topology

namespace KurdykaLojasiewicz

/-- A positive monomial is bounded below by the power of its
smallest active coordinate with exponent equal to the total order. -/
private lemma monomialCoordinateBound {ι : Type*} [Fintype ι] {u exponent : ι → ℝ}
    {i : ι} (hu : ∀ j, 0 < u j) (he : ∀ j, 0 ≤ exponent j)
    (hi : ∀ j, 0 < exponent j → u i ≤ u j) :
    (u i) ^ (∑ j, exponent j) ≤ ∏ j, (u j) ^ exponent j := by
  -- Inactive coordinates make the factor inequality an equality.
  rw [Real.rpow_sum_of_pos (hu i)]
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hu i).le _) (fun j _ ↦ ?_)
  rcases (he j).eq_or_lt with hj | hj
  · rw [← hj, Real.rpow_zero, Real.rpow_zero]
  · exact Real.rpow_le_rpow (hu i).le (hi j hj) hj.le

/-- On a positive coordinate slice, the derivative of a unit
times a monomial has the usual logarithmic derivative formula. -/
private lemma hasDerivAt_unitMulMonomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u exponent : ι → ℝ} (hu : ∀ j, 0 < u j) (i : ι)
    {U : (ι → ℝ) → ℝ} {dU : ℝ} (hU : U u ≠ 0)
    (hD : HasDerivAt (fun r ↦ U (Function.update u i r)) dU (u i)) :
    HasDerivAt (fun r ↦ U (Function.update u i r) *
      ∏ j, (Function.update u i r j) ^ exponent j)
      ((U u * ∏ j, (u j) ^ exponent j) / u i * (exponent i + u i * dU / U u)) (u i) := by
  -- The factors off the chosen coordinate are constant along the slice.
  let m : ℝ := ∏ j ∈ Finset.univ.erase i, (u j) ^ exponent j
  have hSplit (r : ℝ) : (∏ j, Function.update u i r j ^ exponent j) = m * r ^ exponent i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hProd := (Real.hasDerivAt_rpow_const (x := u i) (p := exponent i)
    (.inl (hu i).ne')).const_mul m
  have hRaw := hD.mul hProd
  rw [Function.update_eq_self, Real.rpow_sub_one (hu i).ne'] at hRaw
  have hMonomial := hSplit (u i)
  rw [Function.update_eq_self] at hMonomial
  have hFun : (fun r ↦ U (Function.update u i r) * ∏ j, Function.update u i r j ^ exponent j) =
      (fun r ↦ U (Function.update u i r)) * (fun r ↦ m * r ^ exponent i) := by
    funext r
    rw [Pi.mul_apply, hSplit]
  have hValue : U u * (m * u i ^ exponent i) / u i * (exponent i + u i * dU / U u) =
      dU * (m * u i ^ exponent i) + U u * (m * (exponent i * (u i ^ exponent i / u i))) := by
    field_simp [(hu i).ne', hU]
    ring
  rw [hFun, hMonomial, hValue]
  exact hRaw

open scoped RealInnerProductSpace in
/-- A monomial level chart with bounded slice speeds gives a
power lower bound for every Fréchet subgradient at its sufficiently small levels. -/
private lemma frechetNormGePowerOnMonomialChart {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → EReal} {base : ℝ} {Q : Set (ι → ℝ)} (hOpen : IsOpen Q)
    {x : (ι → ℝ) → E} {U : (ι → ℝ) → ℝ} {exponent : ι → ℝ}
    {m B D : ℝ} (hm : 0 < m) (hB : 0 < B) (hD : 0 < D)
    (he : ∀ j, 0 ≤ exponent j) (hPos : ∀ u ∈ Q, ∀ j, 0 < u j)
    (hUnit : ∀ u ∈ Q, m ≤ U u)
    (hVal : ∀ u ∈ Q, σ (x u) = ((base + U u * ∏ j, (u j) ^ exponent j : ℝ) : EReal))
    (hDeriv : ∀ u ∈ Q, ∀ i, ∃ (dx : E) (dU : ℝ), ‖dx‖ ≤ B ∧ |dU| ≤ D ∧
      HasDerivAt (fun r ↦ x (Function.update u i r)) dx (u i) ∧
      HasDerivAt (fun r ↦ U (Function.update u i r)) dU (u i)) :
    ∃ ε A θ : ℝ, 0 < ε ∧ 0 < A ∧ 0 < θ ∧ θ < 1 ∧
      ∀ u ∈ Q, ∀ v ∈ Subdifferential.frechet σ (x u),
        0 < (σ (x u)).toReal - base → (σ (x u)).toReal - base < ε →
        A * ((σ (x u)).toReal - base) ^ θ ≤ ‖v‖ := by
  classical
  -- A chart with no active coordinate stays a positive distance above the base level.
  let active : Set ι := {i | 0 < exponent i}
  by_cases hActive : active.Nonempty
  swap
  · refine ⟨m, 1, 1 / 2, hm, zero_lt_one, by norm_num, by norm_num, ?_⟩
    intro u hu v hv ht htε
    have hZero (i : ι) : exponent i = 0 :=
      (le_of_not_gt fun hi ↦ hActive ⟨i, hi⟩).antisymm (he i)
    apply False.elim
    have hGap : (σ (x u)).toReal - base = U u := by
      simp only [hVal u hu, EReal.toReal_coe, hZero, Real.rpow_zero, Finset.prod_const_one,
        mul_one, add_sub_cancel_left]
    exact (not_lt_of_ge (hUnit u hu)) (hGap ▸ htε)
  -- Choose a uniform small coordinate threshold using the least positive exponent.
  obtain ⟨k, hk, hMin⟩ := active.exists_min_image exponent (Set.toFinite _) hActive
  have hα : 0 < exponent k := hk
  let order : ℝ := ∑ j, exponent j
  have hOrder : 0 < order := hα.trans_le (Finset.single_le_sum (fun j _ ↦ he j) (Finset.mem_univ k))
  let δ := m * exponent k / (2 * D)
  have hδ : 0 < δ := div_pos (mul_pos hm hα) (mul_pos (by norm_num) hD)
  let q := min (1 / 2) order⁻¹
  have hq : 0 < q := lt_min (by norm_num) (inv_pos.mpr hOrder)
  have hqHalf : q ≤ 1 / 2 := min_le_left ..
  have hqOrder : q ≤ order⁻¹ := min_le_right ..
  let C := (m⁻¹) ^ order⁻¹
  have hC : 0 < C := Real.rpow_pos_of_pos (inv_pos.mpr hm) _
  refine ⟨min 1 (m * δ ^ order), exponent k / (2 * (B * C)), 1 - q,
    lt_min zero_lt_one (mul_pos hm (Real.rpow_pos_of_pos hδ _)),
    div_pos hα (mul_pos (by norm_num) (mul_pos hB hC)), by linarith, by linarith, ?_⟩
  intro u hu v hv ht htε
  let gap := (σ (x u)).toReal - base
  have hGap : gap = U u * ∏ j, (u j) ^ exponent j := by
    simp only [gap, hVal u hu, EReal.toReal_coe, add_sub_cancel_left]
  have hUpos : 0 < U u := hm.trans_le (hUnit u hu)
  obtain ⟨i, hi, hiMin⟩ := active.exists_min_image u (Set.toFinite _) hActive
  have hiPos := hPos u hu i
  have hiOrder : (u i) ^ order ≤ gap / m := by
    refine (le_div_iff₀ hm).2 ?_
    rw [hGap]
    exact mul_le_mul (monomialCoordinateBound (hPos u hu) he hiMin) (hUnit u hu) hm.le
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hPos u hu j).le _) |>.trans_eq (mul_comm ..)
  have hiδ : u i ≤ δ := by
    refine (Real.rpow_le_rpow_iff hiPos.le hδ.le hOrder).1 (hiOrder.trans ?_)
    exact (div_le_iff₀ hm).2 ((lt_of_lt_of_le htε (min_le_right ..)).le.trans_eq (mul_comm ..))
  have hiGap : u i ≤ C * gap ^ q := by
    have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg hiPos.le _) hiOrder (inv_nonneg.mpr hOrder.le)
    rw [Real.rpow_rpow_inv hiPos.le hOrder.ne', div_eq_mul_inv, Real.mul_rpow ht.le
      (inv_nonneg.mpr hm.le), mul_comm] at hRoot
    exact hRoot.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht (htε.le.trans (min_le_left ..)) hqOrder) hC.le)
  -- Differentiate only this smallest active coordinate, using openness for a two-sided slice.
  obtain ⟨dx, dU, hdx, hdU, hxDeriv, hUDeriv⟩ := hDeriv u hu i
  have hSlice : ∀ᶠ r in 𝓝 (u i), Function.update u i r ∈ Q := by
    have hCont : Continuous (fun r : ℝ ↦ Function.update u i r) :=
      continuous_const.update i continuous_id
    have hNear : ∀ᶠ y in 𝓝 u, y ∈ Q := hOpen.mem_nhds hu
    exact hCont.continuousAt.eventually (by simpa only [Function.update_eq_self] using hNear)
  have hvSlice : v ∈ Subdifferential.frechet σ (x (Function.update u i (u i))) := by
    simpa only [Function.update_eq_self] using hv
  have hChain := Subdifferential.inner_deriv_eq_of_mem_frechet hxDeriv
    ((hasDerivAt_unitMulMonomial (hPos u hu) i hUpos.ne' hUDeriv).const_add base)
    (hSlice.mono fun r hr ↦ hVal (Function.update u i r) hr) hvSlice
  rw [← hGap] at hChain
  -- The unit's derivative is too small to cancel even half the active monomial order.
  have hErr : -(exponent k / 2) ≤ u i * dU / U u := by
    have hErrAbs : |u i * dU| ≤ exponent k / 2 * U u := by
      rw [abs_mul, abs_of_pos hiPos]
      calc
        u i * |dU| ≤ δ * D := mul_le_mul hiδ hdU (abs_nonneg _) hδ.le
        _ = exponent k / 2 * m := by
          dsimp [δ]
          field_simp [hD.ne']
        _ ≤ exponent k / 2 * U u := mul_le_mul_of_nonneg_left (hUnit u hu) (by positivity)
    exact (le_div_iff₀ hUpos).mpr (by linarith [neg_abs_le (u i * dU)])
  have hHalf : exponent k / 2 ≤ exponent i + u i * dU / U u := by
    linarith [hMin i hi]
  have hSlope : gap / u i * (exponent k / 2) ≤ ‖v‖ * B := calc
    _ ≤ gap / u i * (exponent i + u i * dU / U u) :=
      mul_le_mul_of_nonneg_left hHalf (div_nonneg ht.le hiPos.le)
    _ = ⟪v, dx⟫ := hChain.symm
    _ ≤ ‖v‖ * ‖dx‖ := real_inner_le_norm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hdx (norm_nonneg _)
  have hScaled : exponent k * gap ≤ 2 * (B * C) * gap ^ q * ‖v‖ := by
    have hFirst : gap * (exponent k / 2) ≤ ‖v‖ * B * u i := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ hiPos] at hSlope
    have hNext := hFirst.trans (mul_le_mul_of_nonneg_left hiGap (mul_nonneg (norm_nonneg _) hB.le))
    linear_combination 2 * hNext
  -- Cancel the positive power of the gap, leaving exponent `1 - q`.
  have hPower : gap ^ (1 - q) * gap ^ q = gap := by
    rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  have hFin : exponent k / (2 * (B * C)) * gap ^ (1 - q) * gap ^ q ≤ ‖v‖ * gap ^ q := by
    rw [mul_assoc, hPower, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (B * C))]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hScaled
  exact le_of_mul_le_mul_right hFin (Real.rpow_pos_of_pos ht _)

/-- A parametrized finite level graph with a positive monomial
gap and bounded coordinate velocities. -/
structure MonomialLevelChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : E → EReal) (base : ℝ) where
  dim : ℕ
  domain : Set (Fin dim → ℝ)
  primal : (Fin dim → ℝ) → E
  exponent : Fin dim → ℝ
  unit : (Fin dim → ℝ) → ℝ
  lower : ℝ
  speed : ℝ
  unitSpeed : ℝ
  isOpen_domain : IsOpen domain
  lower_pos : 0 < lower
  speed_pos : 0 < speed
  unitSpeed_pos : 0 < unitSpeed
  exponent_nonneg : ∀ i, 0 ≤ exponent i
  coord_pos : ∀ u ∈ domain, ∀ i, 0 < u i
  lower_le_unit : ∀ u ∈ domain, lower ≤ unit u
  level_eq : ∀ u ∈ domain, σ (primal u) = ((base + unit u * ∏ i, u i ^ exponent i : ℝ) : EReal)
  slice_deriv : ∀ u ∈ domain, ∀ i, ∃ (dx : E) (dUnit : ℝ), ‖dx‖ ≤ speed ∧ |dUnit| ≤ unitSpeed ∧
    HasDerivAt (fun r ↦ primal (Function.update u i r)) dx (u i) ∧
    HasDerivAt (fun r ↦ unit (Function.update u i r)) dUnit (u i)

/-- A finite family of monomial level charts covering the small positive levels
in a neighborhood gives a power Kurdyka–Łojasiewicz desingularizer at a point
with nonempty limiting subdifferential. -/
lemma atWith_of_monomial_level_cover {κ E : Type*} [Finite κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → WithTop ℝ} {z₀ : E}
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty)
    {V : Set E} (hV : IsOpen V) (hzV : z₀ ∈ V) {η : ℝ} (hη : 0 < η)
    (charts : κ → MonomialLevelChart (WithBot.some ∘ F) (((WithBot.some ∘ F : E → EReal) z₀).toReal))
    (hCover : ∀ y ∈ V, ∀ t : ℝ, 0 < t → t < η →
      F y = ↑(((WithBot.some ∘ F : E → EReal) z₀).toReal + t) →
      ∃ i, y ∈ (charts i).primal '' (charts i).domain) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  classical
  -- Charts on the original finite level graph avoid the need
  -- to interpret quantified definable sets by projections and complements.
  let σ : E → EReal := WithBot.some ∘ F
  let base := (σ z₀).toReal
  -- A Fréchet subgradient guarantees that its point occurs on the finite level graph.
  have hLift {y v : E} (hy : y ∈ V) (hv : v ∈ Subdifferential.frechet σ y)
      (ht : 0 < (σ y).toReal - base) (htη : (σ y).toReal - base < η) :
      ∃ i, y ∈ (charts i).primal '' (charts i).domain := by
    have hReal := EReal.coe_toReal (Subdifferential.mem_frechet_iff.mp hv).2.1.ne WithBot.coe_ne_bot
    exact hCover y hy ((σ y).toReal - base) ht htη (WithBot.coe_injective (by
      rw [add_sub_cancel]
      exact hReal.symm))
  by_cases hIndex : Nonempty κ
  swap
  · -- If there are no charts, the finite level window is empty at Fréchet points.
    refine KurdykaLojasiewicz.atWith_of_frechet_power_bound hz₀
      ⟨V, η, 1, 1 / 2, hV, hzV, hη, zero_lt_one, by norm_num, by norm_num, ?_⟩
    intro y hy v hv ht htη
    obtain ⟨i, _⟩ := hLift hy hv ht htη
    exact (hIndex ⟨i⟩).elim
  have hEach (i : κ) := frechetNormGePowerOnMonomialChart
    (charts i).isOpen_domain (charts i).lower_pos (charts i).speed_pos (charts i).unitSpeed_pos
    (charts i).exponent_nonneg (charts i).coord_pos (charts i).lower_le_unit (charts i).level_eq
    (charts i).slice_deriv
  choose ε A θ hε hA hθ hθ' hPower using hEach
  -- Use the smallest window and slope constant, and the largest exponent.
  obtain ⟨j, _, hj⟩ := Set.exists_min_image Set.univ ε (Set.toFinite _) Set.univ_nonempty
  obtain ⟨k, _, hk⟩ := Set.exists_min_image Set.univ A (Set.toFinite _) Set.univ_nonempty
  obtain ⟨l, _, hl⟩ := Set.exists_max_image Set.univ θ (Set.toFinite _) Set.univ_nonempty
  refine KurdykaLojasiewicz.atWith_of_frechet_power_bound hz₀
    ⟨V, min η (min 1 (ε j)), A k, θ l, hV, hzV, lt_min hη (lt_min zero_lt_one (hε j)),
      hA k, hθ l, hθ' l, ?_⟩
  intro y hy v hv ht htε
  have hη' := htε.trans_le (min_le_left ..)
  have hε' := htε.trans_le (min_le_right ..)
  obtain ⟨i, u, hu, rfl⟩ := hLift hy hv ht hη'
  calc
    _ ≤ A i * ( (σ ((charts i).primal u)).toReal - base) ^ θ i :=
      mul_le_mul (hk i (Set.mem_univ _))
        (Real.rpow_le_rpow_of_exponent_ge ht (hε'.le.trans (min_le_left ..)) (hl i (Set.mem_univ _)))
        (Real.rpow_nonneg ht.le _) (hA i).le
    _ ≤ _ := hPower i u hu v hv ht (hε'.trans_le ((min_le_right ..).trans (hj i (Set.mem_univ _))))

@[expose] public section

namespace MonomialLevelChart

noncomputable section

/-- Project a monomial gap chart through a continuous linear map that preserves
the level equation. Only the primal map and its speed bound change. -/
def project {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gap : X → ℝ} {S : Set X} {σ : E → EReal} {base : ℝ} (P : X →L[ℝ] E)
    (hLevel : ∀ w ∈ S, σ (P w) = ((base + gap w : ℝ) : EReal))
    (c : MonomialLevelChart (fun w ↦ (gap w : EReal)) 0) (hc : Set.MapsTo c.primal c.domain S) :
    MonomialLevelChart σ base := by
  -- Projection leaves the monomial and its unit unchanged and scales the speed bound.
  refine {
    dim := c.dim
    domain := c.domain
    primal := P ∘ c.primal
    exponent := c.exponent
    unit := c.unit
    lower := c.lower
    speed := (‖P‖ + 1) * c.speed
    unitSpeed := c.unitSpeed
    isOpen_domain := c.isOpen_domain
    lower_pos := c.lower_pos
    speed_pos := ?_
    unitSpeed_pos := c.unitSpeed_pos
    exponent_nonneg := c.exponent_nonneg
    coord_pos := c.coord_pos
    lower_le_unit := c.lower_le_unit
    level_eq := ?_
    slice_deriv := ?_ }
  · exact mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one) c.speed_pos
  · intro u hu
    have huGap := EReal.coe_injective (c.level_eq u hu)
    rw [zero_add] at huGap
    rw [Function.comp_apply, hLevel _ (hc hu), huGap]
  · intro u hu i
    obtain ⟨dx, dUnit, hdx, hdUnit, hx, hU⟩ := c.slice_deriv u hu i
    refine ⟨P dx, dUnit, ?_, hdUnit, P.hasFDerivAt.comp_hasDerivAt _ hx, hU⟩
    exact (P.le_opNorm dx).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hdx
      (norm_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one))

end

end MonomialLevelChart

end

/-- The image of a projected monomial level chart is the projection of its
original image. -/
lemma MonomialLevelChart.project_image {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gap : X → ℝ} {S : Set X} {σ : E → EReal} {base : ℝ} (P : X →L[ℝ] E)
    (hLevel : ∀ w ∈ S, σ (P w) = ((base + gap w : ℝ) : EReal))
    (c : MonomialLevelChart (fun w ↦ (gap w : EReal)) 0) (hc : Set.MapsTo c.primal c.domain S) :
    P '' (c.primal '' c.domain) = (c.project P hLevel hc).primal '' (c.project P hLevel hc).domain :=
  Set.image_image ..

/-- A monomial gap chart projects to a monomial level chart with the exact
projected image when the projection preserves levels. -/
lemma MonomialLevelChart.exists_project {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gap : X → ℝ} {S : Set X} {σ : E → EReal} {base : ℝ} (P : X →L[ℝ] E)
    (hLevel : ∀ w ∈ S, σ (P w) = ((base + gap w : ℝ) : EReal))
    (c : MonomialLevelChart (fun w ↦ (gap w : EReal)) 0) (hc : Set.MapsTo c.primal c.domain S) :
    ∃ d : MonomialLevelChart σ base, P '' (c.primal '' c.domain) = d.primal '' d.domain :=
  ⟨c.project P hLevel hc, c.project_image P hLevel hc⟩

/-- A continuously differentiable map has uniformly bounded
coordinate velocities on a compact subset of its open differentiability domain. -/
private lemma existsBoundedCoordinateDerivatives {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {dim : ℕ} {K V : Set (Fin dim → ℝ)} {primal : (Fin dim → ℝ) → E}
    (hK : IsCompact K) (hKV : K ⊆ V) (hV : IsOpen V) (hPrimal : ContDiffOn ℝ 1 primal V) :
    ∃ speed : ℝ, 0 < speed ∧ ∀ u ∈ K, ∀ i : Fin dim, ∃ dx : E, ‖dx‖ ≤ speed ∧
      HasDerivAt (fun r ↦ primal (Function.update u i r)) dx (u i) := by
  -- Compactness bounds the operator norm of the derivative on `K`.
  have hNorm := (hPrimal.continuousOn_fderiv_of_isOpen hV le_rfl).norm.mono hKV
  obtain ⟨bound, hBound⟩ := hK.bddAbove_image hNorm
  refine ⟨max bound 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  intro u hu i
  have hDeriv := (hPrimal.differentiableOn_one u (hKV hu)).differentiableAt
    (hV.mem_nhds (hKV hu))
  have hSlice := hDeriv.hasFDerivAt.comp_hasDerivAt_of_eq (u i)
    (hasDerivAt_update u i (u i)) (Function.update_eq_self i u).symm
  refine ⟨_, ?_, hSlice⟩
  calc
    _ ≤ ‖fderiv ℝ primal u‖ * ‖Pi.single i (1 : ℝ)‖ := (fderiv ℝ primal u).le_opNorm _
    _ = ‖fderiv ℝ primal u‖ := by rw [Pi.norm_single, norm_one, mul_one]
    _ ≤ bound := hBound (Set.mem_image_of_mem _ hu)
    _ ≤ max bound 1 := le_max_left ..

/-- A monomial gap parametrization with a positive unit
and `C¹` extensions over a compact box gives a bounded-speed level chart. -/
private lemma existsMonomialLevelChartOfContDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {σ : E → EReal} {base : ℝ} {dim : ℕ} {domain K V : Set (Fin dim → ℝ)}
    {primal : (Fin dim → ℝ) → E} {unit : (Fin dim → ℝ) → ℝ} {exponent : Fin dim → ℝ}
    (hDomain : IsOpen domain) (hDomK : domain ⊆ K) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKV : K ⊆ V) (hV : IsOpen V) (hPrimal : ContDiffOn ℝ 1 primal V)
    (hUnit : ContDiffOn ℝ 1 unit V) (hPos : ∀ u ∈ K, 0 < unit u)
    (hExponent : ∀ i, 0 ≤ exponent i) (hCoord : ∀ u ∈ domain, ∀ i, 0 < u i)
    (hLevel : ∀ u ∈ domain, σ (primal u) = ((base + unit u * ∏ i, u i ^ exponent i : ℝ) : EReal)) :
    ∃ chart : MonomialLevelChart σ base, chart.primal '' chart.domain = primal '' domain := by
  -- The compact set supplies the lower bound and both derivative bounds.
  obtain ⟨m, hm, hMin⟩ := hK.exists_isMinOn hKne (hUnit.continuousOn.mono hKV)
  obtain ⟨speed, hSpeed, hDeriv⟩ := existsBoundedCoordinateDerivatives hK hKV hV hPrimal
  obtain ⟨unitSpeed, hUnitSpeed, hUnitDeriv⟩ := existsBoundedCoordinateDerivatives hK hKV hV hUnit
  have hSlices (u : Fin dim → ℝ) (hu : u ∈ domain) (i : Fin dim) :
      ∃ (dx : E) (du : ℝ), ‖dx‖ ≤ speed ∧ |du| ≤ unitSpeed ∧
        HasDerivAt (fun r ↦ primal (Function.update u i r)) dx (u i) ∧
        HasDerivAt (fun r ↦ unit (Function.update u i r)) du (u i) := by
    obtain ⟨dx, hdx, hDiff⟩ := hDeriv u (hDomK hu) i
    obtain ⟨du, hdu, hDiffUnit⟩ := hUnitDeriv u (hDomK hu) i
    exact ⟨dx, du, hdx, (Real.norm_eq_abs du) ▸ hdu, hDiff, hDiffUnit⟩
  exact ⟨⟨dim, domain, primal, exponent, unit, unit m, speed, unitSpeed, hDomain, hPos m hm,
    hSpeed, hUnitSpeed, hExponent, hCoord, fun u hu ↦ hMin (hDomK hu), hLevel, hSlices⟩, rfl⟩

/-- A finite family of generalized monomials admits a
common power reparametrization with `C¹` extensions to the whole parameter space. -/
private lemma existsSmoothRamificationOfMonomials {I J : Type*} [Finite I] [Fintype J]
    (exponent : I → J → ℝ) (hExponent : ∀ i j, 0 ≤ exponent i j) :
    ∃ q : ℝ, 1 ≤ q ∧ ∃ feature : I → (J → ℝ) → ℝ,
      (∀ i, ContDiff ℝ 1 (feature i)) ∧
      ∀ i u, (∀ j, 0 ≤ u j) → feature i u = ∏ j, (u j ^ q) ^ exponent i j := by
  -- Choose one power above the reciprocals of all the positive exponents.
  obtain ⟨bound, hBound⟩ := Finite.bddAbove_range (fun pair : I × J ↦ (exponent pair.1 pair.2)⁻¹)
  let q := max 1 bound
  have hq : 1 ≤ q := le_max_left ..
  refine ⟨q, hq, fun i u ↦ ∏ j, u j ^ (q * exponent i j), ?_, ?_⟩
  · intro i
    refine contDiff_prod fun j _ ↦ ?_
    rcases (hExponent i j).eq_or_lt with hz | hp
    · simpa only [← hz, mul_zero, Real.rpow_zero] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : J → ℝ ↦ (1 : ℝ)))
    · have hInv : (exponent i j)⁻¹ ≤ q :=
        (hBound (Set.mem_range_self (i, j))).trans (le_max_right ..)
      have hDiv : 1 / exponent i j ≤ q := by rwa [one_div]
      have hScaled : 1 ≤ q * exponent i j := (div_le_iff₀ hp).mp hDiv
      have hPower : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ (q * exponent i j)) := by
        refine Real.contDiff_rpow_const_of_le (n := 1) ?_
        simpa only [Nat.cast_one] using hScaled
      exact hPower.comp (contDiff_apply ℝ (fun _ : J ↦ ℝ) j)
  · intro i u hu
    exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_mul (hu j) _ _

/-- A positive monomial face chart expressed in finitely
many features gives a bounded-speed level chart with the same image. The
common ramification makes all features differentiable across zero axes. -/
private lemma existsMonomialLevelChartOfFiniteFeatures {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] {σ : E → EReal} {base : ℝ} {dim : ℕ}
    {domain K : Set (Fin dim → ℝ)} {U : Set (I → ℝ)} (hDomain : IsOpen domain)
    (hDomK : domain ⊆ K) (hK : IsCompact K) (hKne : K.Nonempty) (hU : IsOpen U)
    (hKNonneg : ∀ u ∈ K, ∀ j, 0 ≤ u j) (hDomainPos : ∀ u ∈ domain, ∀ j, 0 < u j)
    (powers : I → Fin dim → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (primal : (I → ℝ) → E) (unit : (I → ℝ) → ℝ) (exponent : Fin dim → ℝ)
    (hExponent : ∀ j, 0 ≤ exponent j) (hPrimal : ContDiffOn ℝ 1 primal U)
    (hUnit : ContDiffOn ℝ 1 unit U) :
    let lift (u : Fin dim → ℝ) (i : I) := ∏ j, u j ^ powers i j
    Set.MapsTo lift K U → (∀ u ∈ K, 0 < unit (lift u)) →
    (∀ u ∈ domain, σ (primal (lift u)) = ((base + unit (lift u) * ∏ j, u j ^ exponent j : ℝ) : EReal)) →
    ∃ chart : MonomialLevelChart σ base, chart.primal '' chart.domain = (primal ∘ lift) '' domain := by
  intro lift hLift hPositive hGap
  obtain ⟨q, hq, features, hSmooth, hFeatures⟩ := existsSmoothRamificationOfMonomials powers hPowers
  have hqPos : 0 < q := zero_lt_one.trans_le hq
  let power (u : Fin dim → ℝ) (j : Fin dim) := u j ^ q
  let root (u : Fin dim → ℝ) (j : Fin dim) := u j ^ q⁻¹
  let lift' (u : Fin dim → ℝ) (i : I) := features i u
  let D := power ⁻¹' domain ∩ Set.pi Set.univ (fun _ : Fin dim ↦ Set.Ioi (0 : ℝ))
  let K' := root '' K
  let V := lift' ⁻¹' U
  have hPower : Continuous power := continuous_pi fun j ↦
    (Real.continuous_rpow_const hqPos.le).comp (continuous_apply j)
  have hRoot : Continuous root := continuous_pi fun j ↦
    (Real.continuous_rpow_const (inv_nonneg.mpr hqPos.le)).comp (continuous_apply j)
  have hLift' : ContDiff ℝ 1 lift' := contDiff_pi.mpr hSmooth
  have hD : IsOpen D := (hDomain.preimage hPower).inter
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
  have hDPos (u : Fin dim → ℝ) (hu : u ∈ D) (j : Fin dim) : 0 < u j :=
    hu.2 j (Set.mem_univ j)
  have hPowerRoot {u : Fin dim → ℝ} (hu : ∀ j, 0 ≤ u j) : power (root u) = u :=
    funext fun j ↦ Real.rpow_inv_rpow (hu j) hqPos.ne'
  have hLiftValue {u : Fin dim → ℝ} (hu : ∀ j, 0 ≤ u j) : lift' u = lift (power u) :=
    funext fun i ↦ hFeatures i u hu
  -- The ramified enclosure remains compact, and the feature lift is smooth there.
  have hDK : D ⊆ K' := fun u hu ↦ ⟨power u, hDomK hu.1,
    funext fun j ↦ Real.rpow_rpow_inv (hDPos u hu j).le hqPos.ne'⟩
  have hRootLift {u : Fin dim → ℝ} (hu : u ∈ K) : lift' (root u) = lift u :=
    (hLiftValue (fun j ↦ Real.rpow_nonneg (hKNonneg u hu j) _)).trans
      (congrArg lift (hPowerRoot (hKNonneg u hu)))
  have hKV : K' ⊆ V := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [V, Set.mem_preimage, hRootLift hu] using (hLift hu : lift u ∈ U)
  have hPos : ∀ u ∈ K', 0 < (unit ∘ lift') u := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [Function.comp_apply, hRootLift hu] using hPositive u hu
  -- Gap exponents multiply by the ramification order on the positive domain.
  have hLevel : ∀ u ∈ D, σ ((primal ∘ lift') u) =
      ((base + (unit ∘ lift') u * ∏ j, u j ^ (q * exponent j) : ℝ) : EReal) := by
    intro u hu
    have he := hGap (power u) hu.1
    have hMonomial : (∏ j, power u j ^ exponent j) = ∏ j, u j ^ (q * exponent j) :=
      Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul (hDPos u hu j).le q (exponent j)).symm
    simpa only [Function.comp_apply, hLiftValue (fun j ↦ (hDPos u hu j).le), ← hMonomial] using he
  obtain ⟨chart, hImage⟩ := existsMonomialLevelChartOfContDiff hD hDK
    (hK.image hRoot) (hKne.image root) hKV (hU.preimage hLift'.continuous)
    (hPrimal.comp hLift'.contDiffOn fun _ h ↦ h) (hUnit.comp hLift'.contDiffOn fun _ h ↦ h)
    hPos (fun j ↦ mul_nonneg hqPos.le (hExponent j)) hDPos hLevel
  -- Power and root transport the two image witnesses without changing their values.
  refine ⟨chart, hImage.trans (Set.Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨power u, hu.1, congrArg primal (hLiftValue (fun j ↦ (hDPos u hu j).le)).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    have huK := hDomK hu
    refine ⟨root u, ⟨?_, fun j _ ↦ Real.rpow_pos_of_pos (hDomainPos u hu j) _⟩,
      congrArg primal (hRootLift huK)⟩
    rwa [Set.mem_preimage, hPowerRoot (hKNonneg u huK)]

/-- An image of a positive monomial face described by
smooth functions of finitely many independent monomial coordinates. -/
@[expose] def IsFiniteFeatureLevelImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : E → EReal) (s : Set E) : Prop :=
  ∃ (dim count : ℕ) (domain K : Set (Fin dim → ℝ)) (U : Set (Fin count → ℝ))
    (powers : Fin count → Fin dim → ℝ) (primal : (Fin count → ℝ) → E)
    (unit : (Fin count → ℝ) → ℝ) (exponent : Fin dim → ℝ),
    let lift (u : Fin dim → ℝ) (i : Fin count) := ∏ j, u j ^ powers i j
    IsOpen domain ∧ domain ⊆ K ∧ IsCompact K ∧ K.Nonempty ∧ IsOpen U ∧
      (∀ u ∈ K, ∀ j, 0 ≤ u j) ∧ (∀ u ∈ domain, ∀ j, 0 < u j) ∧
      (∀ i j, 0 ≤ powers i j) ∧ (∀ j, 0 ≤ exponent j) ∧
      ContDiffOn ℝ 1 primal U ∧ ContDiffOn ℝ 1 unit U ∧ Set.MapsTo lift K U ∧
      (∀ u ∈ K, 0 < unit (lift u)) ∧
      (∀ u ∈ domain, σ (primal (lift u)) = (↑(unit (lift u) * ∏ j, u j ^ exponent j) : EReal)) ∧
      (primal ∘ lift) '' domain = s

/-- Ramifying a positive feature-level image gives a
bounded-speed chart without altering the image. -/
lemma IsFiniteFeatureLevelImage.existsMonomialLevelChart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → EReal} {s : Set E}
    (hs : IsFiniteFeatureLevelImage σ s) :
    ∃ chart : MonomialLevelChart σ 0, chart.primal '' chart.domain = s := by
  obtain ⟨_, _, _, _, _, powers, primal, unit, exponent, hD, hDK, hK, hKne, hU, hKNonneg,
    hDPos, hPowers, hExponent, hPrimal, hUnit, hLift, hPos, hGap, hImage⟩ := hs
  -- The zero base removes only the additive offset in the constructor's gap identity.
  obtain ⟨chart, hc⟩ := existsMonomialLevelChartOfFiniteFeatures hD hDK hK hKne hU hKNonneg
    hDPos powers hPowers primal unit exponent hExponent hPrimal hUnit hLift hPos
    (fun u hu ↦ (hGap u hu).trans (congrArg Real.toEReal (zero_add _).symm))
  exact ⟨chart, hc.trans hImage⟩

/-- A smooth map preserving levels carries a finite
feature image to another finite feature image. -/
lemma IsFiniteFeatureLevelImage.image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : E → EReal} {τ : F → EReal} {s : Set E} (hs : IsFiniteFeatureLevelImage σ s)
    (P : E → F) (hP : ContDiff ℝ 1 P) (hLevel : ∀ x ∈ s, τ (P x) = σ x) :
    IsFiniteFeatureLevelImage τ (P '' s) := by
  -- Only the primal map changes; the feature lift and level unit are unchanged.
  obtain ⟨_, _, _, _, _, powers, primal, unit, exponent, hD, hDK, hK, hKne, hU, hKNonneg,
    hDPos, hPowers, hExponent, hPrimal, hUnit, hLift, hPos, hGap, hImage⟩ := hs
  refine ⟨_, _, _, _, _, powers, P ∘ primal, unit, exponent, hD, hDK, hK, hKne, hU, hKNonneg,
    hDPos, hPowers, hExponent, hP.comp_contDiffOn hPrimal, hUnit, hLift, hPos, ?_, ?_⟩
  · intro x hx
    have hMem : (primal ∘ fun u i ↦ ∏ j, u j ^ powers i j) x ∈ s :=
      hImage ▸ Set.mem_image_of_mem _ hx
    exact (hLevel _ hMem).trans (hGap x hx)
  · rw [← hImage, Set.image_image]
    rfl

end KurdykaLojasiewicz
