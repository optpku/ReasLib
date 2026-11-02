module

public import ReasLib.Optimization.Proximal.Optimality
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
