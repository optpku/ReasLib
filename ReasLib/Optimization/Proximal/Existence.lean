module

public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Analysis.Normed.Coercive
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Convex.Subdifferential.Existence
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- If `f` is lower semicontinuous, then its proximal objective at `x` is lower semicontinuous. -/
public theorem lowerSemicontinuous_proximal_objective
    {f : E → EReal} (hf_closed : LowerSemicontinuous f) (x : E) :
    LowerSemicontinuous (proximal_objective f x) := by
  have hpenalty_closed : LowerSemicontinuous
      (fun u : E ↦ ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) :=
    continuous_real_isClosed (by fun_prop)
  simpa only [proximal_objective_apply] using!
    hf_closed.add' hpenalty_closed <| fun u ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
variable [ProperSpace E]

/-- On a proper normed additive commutative group, the proximal set at `x` is nonempty if
`f` is lower semicontinuous and its proximal objective at `x` is coercive. -/
public theorem prox_nonempty_of_closed_and_proximal_objective_coercive
    (f : E → EReal) (hf_closed : LowerSemicontinuous f) (x : E)
    (hcoercive : IsCoerciveExtendedRealFunction (proximal_objective f x)) :
    (prox[f] x).Nonempty := by
  rcases attains_min_on_closed_set_of_coercive (proximal_objective f x)
      (lowerSemicontinuous_proximal_objective hf_closed x) hcoercive isClosed_univ
      (by simpa using hcoercive.effective_domain_nonempty) with ⟨u, -, hu⟩
  refine ⟨u, ?_⟩
  simpa [mem_proximal_mapping_iff] using hu

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
variable [ProperSpace E]
open Set Filter EuclideanGeometry

/-- The proximal objective of a proper convex extended-real-valued function on a proper real
inner product space is coercive at every base point. -/
public theorem proximal_objective_coercive_of_proper_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x : E) :
    IsCoerciveExtendedRealFunction (proximal_objective f x) := by
  -- Local instance justification (proof-local temporary data): ProperSpace E implies local compactness, which supplies FiniteDimensional ℝ E for the canonical intrinsic-interior and algebraic-subgradient APIs and the conversion to a continuous linear functional; no finite-dimensional hypothesis is added to the theorem.
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  rcases (intrinsicInterior_nonempty (effective_domain_convex_of_is_convex_function hf_convex)).2
      hf_proper.effective_domain_nonempty with ⟨u0, hu0ri⟩
  have hu0_eff : u0 ∈ effective_domain f := intrinsicInterior_subset hu0ri
  rcases subdifferential_nonempty_at_relativeInterior_point f u0 hf_convex hu0ri with ⟨g0, hg0⟩
  let g0c : StrongDual ℝ E := LinearMap.toContinuousLinearMap g0
  refine
    { ne_bot := ?_, effective_domain_nonempty := ?_, tendsto_top := ?_ }
  · intro u
    -- The quadratic penalty is finite, so the proximal objective inherits `f`'s exclusion of `⊥`.
    rw [proximal_objective_apply, EReal.add_ne_bot_iff]
    exact ⟨hf_proper.ne_bot u, EReal.coe_ne_bot _⟩
  · refine hf_proper.effective_domain_nonempty.mono ?_
    intro u hu
    -- Any finite point of `f` stays finite after adding the quadratic penalty.
    rw [mem_effective_domain] at hu ⊢
    simpa [proximal_objective_apply] using!
      EReal.add_lt_top hu.ne (EReal.coe_ne_top _)
  · rw [EReal.tendsto_nhds_top_iff_real]
    intro b
    have hg0' := (mem_subdifferential.mp hg0).2
    let c : ℝ := (f u0).toReal - ‖g0c‖ * ‖u0‖ - (‖x‖ + ‖g0c‖) ^ (2 : ℕ)
    have hlower : ∀ u : E,
        (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal) ≤ proximal_objective f x u := by
      intro u
      -- The subgradient inequality gives an affine lower support for `f`.
      have hsubgrad : f u0 + (g0 u - g0 u0 : EReal) ≤ f u := by
        simpa [LinearMap.map_sub] using hg0' u
      have hlinear : -(‖g0c‖ * (‖u‖ + ‖u0‖)) ≤ g0 u - g0 u0 := by
        have hop : ‖g0c (u - u0)‖ ≤ ‖g0c‖ * ‖u - u0‖ := g0c.le_opNorm (u - u0)
        have htri : ‖u - u0‖ ≤ ‖u‖ + ‖u0‖ := by
          simpa [sub_eq_add_neg, add_comm] using norm_sub_le u u0
        have hleft : -(‖g0c‖ * ‖u - u0‖) ≤ g0c (u - u0) :=
          neg_le_of_abs_le hop
        have hmul : ‖g0c‖ * ‖u - u0‖ ≤ ‖g0c‖ * (‖u‖ + ‖u0‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        calc
          -(‖g0c‖ * (‖u‖ + ‖u0‖)) ≤ -(‖g0c‖ * ‖u - u0‖) := by nlinarith
          _ ≤ g0c (u - u0) := hleft
          _ = g0 u - g0 u0 := by simp [g0c, LinearMap.map_sub]
      -- The quadratic penalty controls the translation by `x`.
      have hquad : (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≥
          (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - ‖x‖ * ‖u‖ := by
        have hnorm := norm_sub_sq_real u x
        nlinarith [real_inner_le_norm u x]
      -- Absorb the remaining linear term into a quarter of the quadratic growth.
      have habsorb : (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖ := by
        nlinarith [sq_nonneg (‖u‖ / 2 - (‖x‖ + ‖g0c‖))]
      have habsorb' :
          (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c ≤
            (f u0).toReal - ‖g0c‖ * ‖u0‖ +
              ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) := by
        dsimp [c]
        nlinarith [habsorb]
      have hrough :
          (f u0).toReal - ‖g0c‖ * ‖u0‖ +
              ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) ≤
            (f u0).toReal + (g0 u - g0 u0) + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
        nlinarith [hlinear, hquad]
      calc
        (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal)
            ≤ ((((f u0).toReal - ‖g0c‖ * ‖u0‖) +
                ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) : ℝ) : EReal) := by
              exact_mod_cast habsorb'
        _ ≤ ((((f u0).toReal : ℝ) + (g0 u - g0 u0) +
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
              exact_mod_cast hrough
        _ = f u0 + ((g0 u - g0 u0 : ℝ) : EReal) +
            ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simp [EReal.coe_toReal (mem_effective_domain.mp hu0_eff).ne (hf_proper.ne_bot u0),
                add_assoc]
        _ ≤ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simpa [add_assoc, add_left_comm, add_comm] using
                add_le_add_right hsubgrad
                  ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal)
        _ = proximal_objective f x u := by
              simp [proximal_objective_apply]
    have hquad_tendsto :
        Tendsto (fun u : E ↦ (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c) (comap norm atTop) atTop := by
      have hpow : Tendsto (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ (2 : ℕ)) atTop atTop := by
        exact Filter.tendsto_const_mul_pow_atTop (n := 2) (by norm_num) (by norm_num)
      have hpowc : Tendsto (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ (2 : ℕ) + c) atTop atTop := by
        simpa using tendsto_atTop_add_const_right atTop c hpow
      exact hpowc.comp
        (Filter.tendsto_comap : Tendsto norm (comap norm atTop) atTop)
    filter_upwards [hquad_tendsto.eventually_gt_atTop b] with u hu
    exact lt_of_lt_of_le
      (show (b : EReal) < (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal) by
        exact_mod_cast hu)
      (hlower u)

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
variable [ProperSpace E]
open Set Filter EuclideanGeometry

/-- Two proximal points of a proper convex extended-real-valued function at the same base point
in a real inner product space coincide. -/
public theorem eq_of_mem_proximal_mapping_of_mem_proximal_mapping
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x y z : E)
    (hy : y ∈ prox[f] x) (hz : z ∈ prox[f] x) : y = z := by
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy hz
  rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_eff⟩
  have hy_eff : y ∈ effective_domain f := by
    -- Compare the minimizing value at `y` with one finite comparison point in the domain of `f`.
    have hy_obj : proximal_objective f x y ≤ proximal_objective f x u0 := hy u0
    have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
      simpa [proximal_objective_apply] using!
        EReal.add_lt_top (mem_effective_domain.mp hu0_eff).ne (EReal.coe_ne_top _)
    have hy_top' : proximal_objective f x y < ⊤ := lt_of_le_of_lt hy_obj hu0_obj_top
    have hy_top : f y ≠ ⊤ := by
      intro hfy
      have hobj_top : proximal_objective f x y = ⊤ := by
        rw [proximal_objective_apply, hfy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hobj_top] at hy_top'
      simp at hy_top'
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hy_top)
  have hz_eff : z ∈ effective_domain f := by
    -- The same finiteness argument applies to `z`.
    have hz_obj : proximal_objective f x z ≤ proximal_objective f x u0 := hz u0
    have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
      simpa [proximal_objective_apply] using!
        EReal.add_lt_top (mem_effective_domain.mp hu0_eff).ne (EReal.coe_ne_top _)
    have hz_top' : proximal_objective f x z < ⊤ := lt_of_le_of_lt hz_obj hu0_obj_top
    have hz_top : f z ≠ ⊤ := by
      intro hfz
      have hobj_top : proximal_objective f x z = ⊤ := by
        rw [proximal_objective_apply, hfz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hobj_top] at hz_top'
      simp at hz_top'
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hz_top)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num
  have hm_eq : midpoint ℝ y z = (1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z := by
    calc
      midpoint ℝ y z = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z := by
        simpa [smul_add] using midpoint_eq_smul_add ℝ y z
      _ = (1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z := by
        congr 1
        ring
  have hm_eff : midpoint ℝ y z ∈ effective_domain f := by
    -- Convexity keeps the midpoint inside the effective domain.
    simpa [hm_eq] using
      combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hz_eff hhalf
  let py : ℝ := (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)
  let pz : ℝ := (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)
  let pm : ℝ := (f (midpoint ℝ y z)).toReal + (1 / 2 : ℝ) * ‖midpoint ℝ y z - x‖ ^ (2 : ℕ)
  have hpy : proximal_objective f x y = (py : EReal) := by
    simp [py, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)]
  have hpz : proximal_objective f x z = (pz : EReal) := by
    simp [pz, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)]
  have hpm : proximal_objective f x (midpoint ℝ y z) = (pm : EReal) := by
    simp [pm, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hm_eff).ne (hf_proper.ne_bot _)]
  have hy_le_pm : py ≤ pm := by
    -- Both `y` and `z` minimize the same proximal objective, so each is no larger than the
    -- midpoint value.
    have htmp := hy (midpoint ℝ y z)
    rw [hpy, hpm] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hz_le_pm : pz ≤ pm := by
    have htmp := hz (midpoint ℝ y z)
    rw [hpz, hpm] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpy_le_pz : py ≤ pz := by
    have htmp := hy z
    rw [hpy, hpz] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpz_le_py : pz ≤ py := by
    have htmp := hz y
    rw [hpz, hpy] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpy_eq_pz : py = pz := le_antisymm hpy_le_pz hpz_le_py
  have hmid_real : (f (midpoint ℝ y z)).toReal ≤ ((f y).toReal + (f z).toReal) / 2 := by
    have hconv_real := convexOn_toReal_of_is_convex_function hf_convex
      (fun u _ ↦ hf_proper.ne_bot u)
    have hconv_mid :
        (f ((1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z)).toReal ≤
          (1 / 2 : ℝ) • (f y).toReal + (1 - (1 / 2 : ℝ)) • (f z).toReal :=
      hconv_real.2 hy_eff hz_eff (by norm_num) (by norm_num) (by norm_num)
    rw [← hm_eq] at hconv_mid
    norm_num [smul_eq_mul] at hconv_mid
    linarith
  have hmid_quad : (1 / 2 : ℝ) * ‖midpoint ℝ y z - x‖ ^ (2 : ℕ) =
      (1 / 4 : ℝ) * (‖y - x‖ ^ (2 : ℕ) + ‖z - x‖ ^ (2 : ℕ)) -
        (1 / 8 : ℝ) * ‖y - z‖ ^ (2 : ℕ) := by
    -- The Euclidean midpoint identity isolates the strict loss term `‖y - z‖² / 8`.
    have hdist := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      x y z
    have hdist' : ‖y - x‖ ^ (2 : ℕ) + ‖z - x‖ ^ (2 : ℕ) =
        2 * (‖midpoint ℝ y z - x‖ ^ (2 : ℕ) + (‖y - z‖ / 2) ^ (2 : ℕ)) := by
      simpa [dist_eq_norm, norm_sub_rev, add_comm, add_left_comm, add_assoc] using hdist
    nlinarith [hdist']
  have hpm_upper : pm ≤ (py + pz) / 2 - (1 / 8 : ℝ) * ‖y - z‖ ^ (2 : ℕ) := by
    -- Combining convexity of `f` with the quadratic midpoint identity yields a strict upper bound
    -- unless `y = z`.
    dsimp [pm, py, pz]
    nlinarith [hmid_real, hmid_quad]
  have hnorm_sq : ‖y - z‖ ^ (2 : ℕ) = 0 := by
    nlinarith [hy_le_pm, hz_le_pm, hpm_upper, hpy_eq_pz]
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq))

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
variable [ProperSpace E]
open Set Filter EuclideanGeometry

/-- The proximal set of a proper lower semicontinuous convex extended-real-valued function on a
proper real inner product space is a singleton at every base point. -/
public theorem prox_eq_singleton_of_proper_closed_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∃ y : E, prox[f] x = {y} := by
  have hcoercive := proximal_objective_coercive_of_proper_convex f hf_proper hf_convex x
  rcases attains_min_on_closed_set_of_coercive (proximal_objective f x)
      (lowerSemicontinuous_proximal_objective hf_closed x) hcoercive isClosed_univ
      (by simpa using hcoercive.effective_domain_nonempty) with ⟨y, -, hy_min⟩
  refine ⟨y, Set.eq_singleton_iff_unique_mem.2 ?_⟩
  constructor
  · -- The chosen minimizer is, by definition, a proximal point.
    simpa [mem_proximal_mapping_iff] using hy_min
  · intro z hz
    -- Any other proximal point coincides with `y` by uniqueness.
    exact eq_of_mem_proximal_mapping_of_mem_proximal_mapping f hf_proper hf_convex x z y hz
      (by simpa [mem_proximal_mapping_iff] using hy_min)

end


section
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A proper lower-semicontinuous convex extended-real-valued function admits a global affine minorant. -/
lemma exists_affine_minorant_of_proper_closed_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∃ l : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ y, ((l y + c : ℝ) : EReal) ≤ f y := by
  -- Separate a point strictly below the epigraph from the closed convex real epigraph.
  rcases hf_proper.effective_domain_nonempty with ⟨x0, hx0_eff⟩
  have hx0_top : f x0 ≠ ⊤ := (mem_effective_domain.mp hx0_eff).ne
  have hx0_bot : f x0 ≠ ⊥ := hf_proper.ne_bot x0
  let a : ℝ := (f x0).toReal - 1
  have hx0_val : f x0 = (((f x0).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hx0_top hx0_bot).symm
  have hax : (a : EReal) < f x0 := by
    rw [hx0_val]
    dsimp [a]
    exact_mod_cast sub_lt_self ((f x0).toReal) zero_lt_one
  have hconv : Convex ℝ (realEpigraph f) := by
    simpa [realEpigraph, is_convex_function] using hf_convex
  have hclosed : IsClosed (realEpigraph f) :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph f).1 hf_closed
  have hpoint_out : (x0, a) ∉ realEpigraph f := by
    simpa [realEpigraph, not_le] using hax
  obtain ⟨L, u, hLu, hLepi⟩ :=
    geometric_hahn_banach_point_closed hconv hclosed hpoint_out
  let l0 : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let k : ℝ := L (((0 : E), (1 : ℝ)))
  have hk_eval (y : E) (t : ℝ) : L (y, t) = l0 y + k * t := by
    have hk : (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t = k * t := by
      calc
        (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t = L (((0 : E), t)) := rfl
        _ = L (t • (((0 : E), (1 : ℝ)))) := by simp
        _ = t * L (((0 : E), (1 : ℝ))) := by
          rw [ContinuousLinearMap.map_smul]
          simp [smul_eq_mul]
        _ = k * t := by simp [k, mul_comm]
    calc
      L (y, t) = (L.comp (ContinuousLinearMap.inl ℝ E ℝ)) y +
          (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t := by
            simpa using (ContinuousLinearMap.comp_inl_add_comp_inr L (y, t)).symm
      _ = l0 y + k * t := by rw [hk]
  have hx0_mem : (x0, (f x0).toReal) ∈ realEpigraph f := by
    rw [realEpigraph]
    change f x0 ≤ (((f x0).toReal : ℝ) : EReal)
    rw [EReal.coe_toReal hx0_top hx0_bot]
  have hk_pos : 0 < k := by
    -- Evaluating the separator at the two points above `x0` forces a positive vertical coefficient.
    have hsep : L (x0, a) < L (x0, (f x0).toReal) := hLu.trans (hLepi _ hx0_mem)
    rw [hk_eval, hk_eval] at hsep
    dsimp [a] at hsep
    linarith
  let l : E →L[ℝ] ℝ := -((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) • l0
  let c : ℝ := (((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0 + a)
  refine ⟨l, c, ?_⟩
  intro y
  by_cases hy_top : f y = ⊤
  · simp [hy_top]
  · have hy_bot : f y ≠ ⊥ := hf_proper.ne_bot y
    have hy_mem : (y, (f y).toReal) ∈ realEpigraph f := by
      rw [realEpigraph]
      change f y ≤ (((f y).toReal : ℝ) : EReal)
      rw [EReal.coe_toReal hy_top hy_bot]
    have hsep : L (x0, a) < L (y, (f y).toReal) := hLu.trans (hLepi _ hy_mem)
    rw [hk_eval, hk_eval] at hsep
    have hreal : -(((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 y) +
        ((((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0) + a) ≤ (f y).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hsep.le (inv_nonneg.mpr hk_pos.le)
      have hk_ne : k ≠ 0 := by linarith
      dsimp only
      field_simp [hk_ne] at hmul ⊢
      linarith
    have hcoe : (((-(((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 y) +
        ((((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0) + a) : ℝ)) : EReal) ≤
        (((f y).toReal : ℝ) : EReal) :=
      EReal.coe_le_coe hreal
    have hy_val : f y = (((f y).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal hy_top hy_bot).symm
    rw [hy_val]
    simpa [l, c, EReal.coe_add] using hcoe

/-- A global affine minorant yields a uniform lower bound for the Moreau penalized objective. -/

lemma moreau_penalized_objective_bounded_below
    (f : E → EReal) (μ : PosReal) (x : E) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hminor : ∀ y, ((l y + c : ℝ) : EReal) ≤ f y) :
    ∃ B : ℝ, ∀ y,
      (B : EReal) ≤ f y + ((((1 / (2 * μ) : ℝ) * ‖x - y‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  refine ⟨l x + c - (μ : ℝ) / 2 * ‖l‖ ^ (2 : ℕ), ?_⟩
  intro y
  set r : ℝ := ‖x - y‖
  set s : ℝ := ‖l‖
  have hlin_abs : |l (x - y)| ≤ s * r := by
    simpa [r, s, Real.norm_eq_abs] using l.le_opNorm (x - y)
  have hlin_upper : l (x - y) ≤ s * r := (abs_le.mp hlin_abs).2
  have hquad : -(μ : ℝ) / 2 * s ^ (2 : ℕ) ≤ -s * r + (1 / (2 * μ) : ℝ) * r ^ (2 : ℕ) := by
    have hsq' : 0 ≤ r ^ (2 : ℕ) - 2 * (μ : ℝ) * s * r + (μ : ℝ) ^ (2 : ℕ) * s ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (r - (μ : ℝ) * s)]
    have hμ_ne : (μ : ℝ) ≠ 0 := by
      exact_mod_cast μ.2.ne'
    field_simp [hμ_ne]
    nlinarith [hsq']
  have hy_lin : l y = l x - l (x - y) := by
    have hxy : x - (x - y) = y := by abel
    calc
      l y = l (x - (x - y)) := by rw [hxy]
      _ = l x - l (x - y) := by rw [map_sub]
  have hreal : l x + c - (μ : ℝ) / 2 * s ^ (2 : ℕ) ≤
      l y + c + (1 / (2 * μ) : ℝ) * r ^ (2 : ℕ) := by
    rw [hy_lin]
    nlinarith
  have hcoe :
      (((l x + c - (μ : ℝ) / 2 * s ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (((l y + c + (1 / (2 * μ) : ℝ) * r ^ (2 : ℕ) : ℝ)) : EReal) :=
    EReal.coe_le_coe hreal
  let p : EReal := ((((1 / (2 * μ) : ℝ) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal)
  have hminor_add : ((l y + c : ℝ) : EReal) + p ≤ f y + p := by
    simpa [p, add_comm] using add_le_add_right (hminor y) p
  simpa [r, s, p, EReal.coe_add, add_assoc, add_left_comm, add_comm] using hcoe.trans hminor_add

/-- Properness gives a finite upper bound on the Moreau envelope. -/

lemma moreau_envelope_ne_top_of_proper
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f) (x : E) :
    M[μ, f] x ≠ ⊤ := by
  -- Evaluate the infimum at one point where `f` is finite.
  rcases hf_proper.effective_domain_nonempty with ⟨y0, hy0_eff⟩
  have hy0_top : f y0 ≠ ⊤ := (mem_effective_domain.mp hy0_eff).ne
  have hy0_bot : f y0 ≠ ⊥ := hf_proper.ne_bot y0
  let r : ℝ := (f y0).toReal + (1 / (2 * μ) : ℝ) * ‖x - y0‖ ^ (2 : ℕ)
  have hupper : M[μ, f] x ≤ (r : EReal) := by
    have hy0_val : f y0 = (((f y0).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal hy0_top hy0_bot).symm
    rw [moreau_envelope_apply]
    calc
      (⨅ u : E, f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ) : ℝ)) : EReal)) ≤
          f y0 + ((((1 / (2 * μ) : ℝ) * ‖x - y0‖ ^ (2 : ℕ) : ℝ)) : EReal) :=
            iInf_le _ y0
      _ = (r : EReal) := by
            rw [hy0_val]
            simp [r, EReal.coe_add]
  intro htop
  rw [htop] at hupper
  exact EReal.coe_ne_top r (top_le_iff.mp hupper)

/-- Proper closed convexity gives a finite lower bound on the Moreau envelope. -/

lemma moreau_envelope_ne_bot_of_proper_closed_convex
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    M[μ, f] x ≠ ⊥ := by
  -- Route correction: pointwise `f y ≠ ⊥` is not enough; we first build a global affine lower
  -- support and let the quadratic term dominate it.
  rcases exists_affine_minorant_of_proper_closed_convex f hf_proper hf_closed hf_convex with
    ⟨l, c, hminor⟩
  rcases moreau_penalized_objective_bounded_below f μ x l c hminor with ⟨B, hB⟩
  have hlower : (B : EReal) ≤ M[μ, f] x := by
    simpa [moreau_envelope_apply] using (le_iInf hB : (B : EReal) ≤ ⨅ u : E,
      f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ) : ℝ)) : EReal))
  intro hbot
  rw [hbot] at hlower
  exact EReal.coe_ne_bot B (le_bot_iff.mp hlower)

/-- If `f` is a proper closed convex extended-real-valued function and `μ > 0`,
then the Moreau envelope is real-valued at every point. -/

theorem moreau_envelope_eq_real_of_proper_convex
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x : E) :
    ∃ r : ℝ, M[μ, f] x = (r : EReal) := by
  -- The previous two lemmas show that the envelope value is a genuine finite extended real.
  have hne_top : M[μ, f] x ≠ ⊤ := moreau_envelope_ne_top_of_proper f μ hf_proper x
  have hne_bot : M[μ, f] x ≠ ⊥ :=
    moreau_envelope_ne_bot_of_proper_closed_convex f μ hf_proper hf_closed hf_convex x
  exact ⟨(M[μ, f] x).toReal, (EReal.coe_toReal hne_top hne_bot).symm⟩


/-- Under proper closed convex assumptions, the real-valued Moreau envelope is convex on all of `E`. -/
theorem moreau_envelope_toReal_convexOn_of_proper_convex
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) :
    ConvexOn ℝ Set.univ (fun x ↦ (M[μ, f] x).toReal) := by
  have hne_bot : ∀ x ∈ effective_domain (M[μ, f]), M[μ, f] x ≠ ⊥ := by
    intro x hx
    rcases moreau_envelope_eq_real_of_proper_convex f μ hf_proper hf_closed hf_convex x with ⟨r, hr⟩
    rw [hr]
    simp
  have hdomain : effective_domain (M[μ, f]) = Set.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      rcases moreau_envelope_eq_real_of_proper_convex f μ hf_proper hf_closed hf_convex x with ⟨r, hr⟩
      rw [mem_effective_domain, hr]
      simp
  simpa [hdomain] using
    convexOn_toReal_of_is_convex_function
      (moreau_envelope_is_convex_of_convex f μ hf_convex) hne_bot

end
