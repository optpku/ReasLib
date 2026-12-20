/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialExistence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting inequalities for two-block convex objectives

The split objective combines a jointly convex real-valued function on a
product space with an extended-real penalty on the second block. The module
derives supporting inequalities for the separate slices and passes a
supporting inequality on the product to the partial infimum when its base
value is attained.

At a finite attained minimum over the second block, the corresponding frozen
slice touches the marginal from above. If the slice is differentiable there,
its Fréchet derivative gives an affine lower bound on the marginal at
competitors with value above minus infinity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 14.
-/

@[expose] public section

open scoped ENNReal

universe u

noncomputable section

variable {E V : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A jointly convex real-valued term plus a convex extended-real penalty depending on the second coordinate is convex on the product space. -/
lemma joint_convex_split_objective_is_convex_function
    {h : E × V → ℝ} {q : V → EReal}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hq_ne_bot : ∀ v : V, q v ≠ ⊥)
    (hq_convex : is_convex_function q) :
    is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2) := by
  have hh_pair : is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal))) := by
    simpa using Function.toEReal_isConvexFunction hh_convex
  have hq_pair : is_convex_function (fun p : E × V ↦ q p.2) := by
    simpa using
      is_convex_function_precompose_linearMap_add
        (f := q)
        hq_convex
        (LinearMap.snd ℝ E V)
        (0 : V)
  have hh_pair_ne_bot : ∀ p : E × V, (((h p : ℝ) : EReal)) ≠ ⊥ := by
    intro p
    simp
  have hq_pair_ne_bot : ∀ p : E × V, q p.2 ≠ ⊥ := fun p ↦ hq_ne_bot p.2
  simpa [Pi.add_apply] using
    is_convex_function_pointwise_add hh_pair hq_pair hh_pair_ne_bot hq_pair_ne_bot

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Reattaching a frozen inactive penalty preserves the active-slice support inequality. -/
lemma active_slice_support_with_frozen_inactive_penalty
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g) :
    ∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal) := by
  intro y
  simpa [add_assoc, add_left_comm, add_comm] using
    add_le_add_right (hactive_subgrad.2 y) (q v0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A zero inactive-slice subgradient is equivalent to the corresponding frozen active-point
support inequality. -/
lemma inactive_slice_support_of_zero_subgradient
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V}
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    ∀ v : V,
      (((h (x0, v) : ℝ) : EReal)) + q v ≥
        (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  intro v
  simpa using hzero_subgrad.2 v

/-- An active-slice subgradient and a zero inactive-slice subgradient yield the corresponding active and inactive support inequalities. -/
lemma pair_support_of_active_slice_subgradient_and_inactive_zero_subgradient
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hH_convex :
      is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2))
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g)
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    (∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal)) ∧
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  let _ := hH_convex
  have hactive_support :
      ∀ y : E,
        (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
          ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal) :=
    active_slice_support_with_frozen_inactive_penalty
      (q := q)
      (x0 := x0)
      (v0 := v0)
      (g := g)
      hactive_subgrad
  have hinactive_support :
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0 :=
    inactive_slice_support_of_zero_subgradient
      (h := h)
      (q := q)
      (x0 := x0)
      (v0 := v0)
      hzero_subgrad
  exact ⟨hactive_support, hinactive_support⟩


open scoped Topology

/-- A supporting affine lower bound on a pair objective descends to its partial
infimum if the base fiber attains its infimum. -/
lemma partial_infimum_support_of_attained_pair_support
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : E × V → EReal) (x0 : E) (v0 : V) (g : Module.Dual ℝ E)
    (hattained :
      sInf (Set.range (fun v : V ↦ H (x0, v))) = H (x0, v0))
    (hsupport :
      ∀ y : E, ∀ v : V, H (y, v) ≥ H (x0, v0) + (g (y - x0) : EReal)) :
    ∀ y : E,
      sInf (Set.range (fun v : V ↦ H (y, v))) ≥
        sInf (Set.range (fun v : V ↦ H (x0, v))) + (g (y - x0) : EReal) := by
  intro y
  -- Rewrite the base fiber infimum through the attained minimizer before descending the support
  -- inequality to the entire target fiber.
  rw [hattained]
  refine le_sInf ?_
  rintro _ ⟨v, rfl⟩
  -- Every point in the `y`-fiber lies above the same supporting affine lower bound.
  exact hsupport y v

/-- Convexity and differentiability of the active slice make its Fréchet
derivative a genuine subgradient of the active-slice extended-real function. -/
lemma active_slice_fderiv_is_subgradient
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {x0 : E} {v0 : V}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hslice_diff : DifferentiableAt ℝ (fun z : E ↦ h (z, v0)) x0) :
    is_subgradient_at
      (fun x : E ↦ (((h (x, v0) : ℝ) : EReal)))
      x0
      (fderiv ℝ (fun z : E ↦ h (z, v0)) x0) := by
  have hslice_convex : ConvexOn ℝ Set.univ (fun z : E ↦ h (z, v0)) := by
    let phi : E →ᵃ[ℝ] E × V :=
      (LinearMap.inl ℝ E V).toAffineMap + AffineMap.const ℝ E (0, v0)
    have hphi : (fun z ↦ phi z) = fun z ↦ (z, v0) := by
      funext z
      simp [phi]
    -- Restrict joint convexity to the active affine slice through `v0`.
    simpa [Function.comp, hphi] using! hh_convex.comp_affineMap phi
  rw [is_subgradient_at_coe_iff]
  intro y
  -- The derivative of a convex real-valued slice supplies the supporting affine lower bound.
  exact hslice_convex.firstOrder_of_hasFDerivAt
    hslice_diff.hasFDerivAt (Set.mem_univ _) (Set.mem_univ _)

/-- Exact minimization of the inactive split slice makes the zero
functional a subgradient of that one-variable slice objective. -/
lemma zero_mem_subdifferential_of_exact_inactive_split_minimizer
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V}
    (hv0_mem :
      v0 ∈ effective_domain (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v))
    (hmin :
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0) :
    (0 : Module.Dual ℝ V) ∈
      subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0 := by
  have hdom :
      (effective_domain (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v)).Nonempty :=
    ⟨v0, hv0_mem⟩
  -- Convert the pointwise exact-minimizer inequality to the Fermat criterion.
  refine (isMinOn_univ_iff_zero_mem_subdifferential hdom).mp ?_
  rw [isMinOn_univ_iff]
  intro v
  simpa using hmin v

/-- The inactive marginal
`η(x) = inf_v (h(x, v) + q(v))` is convex whenever the split objective is jointly convex. -/
private lemma inactive_split_marginal_is_convex_function
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {q : V → EReal}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hq_ne_bot : ∀ v : V, q v ≠ ⊥)
    (hq_convex : is_convex_function q) :
    is_convex_function
      (fun x : E ↦ sInf (Set.range (fun v : V ↦ (((h (x, v) : ℝ) : EReal)) + q v))) := by
  let H : E × V → EReal := fun p ↦ (((h p : ℝ) : EReal)) + q p.2
  have hH : is_convex_function H :=
    joint_convex_split_objective_is_convex_function
      hh_convex hq_ne_bot hq_convex
  -- Apply the partial-infimum convexity theorem to the split objective `H`.
  simpa [H] using partial_infimum_is_convex_function hH

/-- Every frozen inactive point `v0` gives an upper bound on the inactive
marginal `η(x) = inf_v (h(x, v) + q(v))`. -/
private lemma inactive_split_marginal_le_frozen_slice_value
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {q : V → EReal} {x : E} {v0 : V} :
    sInf (Set.range (fun v : V ↦ (((h (x, v) : ℝ) : EReal)) + q v)) ≤
      (((h (x, v0) : ℝ) : EReal)) + q v0 := by
  -- The frozen value at `v0` is one witness in the defining fiber of the infimum.
  exact sInf_le ⟨v0, by simp⟩

/-- If a convex extended-real marginal touches a differentiable real
majorant at `x0`, then the derivative of that majorant supports the marginal at any fixed
competitor whose marginal value is not `-∞`. -/
private lemma convex_contact_ne_bot
    {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : E → EReal} {chi : E → ℝ} {x0 : E}
    (heta_convex : is_convex_function eta)
    (heta_le_chi : ∀ x : E, eta x ≤ (chi x : EReal))
    (heta_x0_eq : eta x0 = (chi x0 : EReal)) :
    ∀ z : E, eta z ≠ ⊥ := by
  intro z
  by_contra hz
  let w : E := (2 : ℝ) • x0 - z
  let rz : ℝ := 2 * chi x0 - chi w - 1
  have hz_epi : ((z, rz) : E × ℝ) ∈ {p : E × ℝ | eta p.1 ≤ (p.2 : EReal)} := by
    simp [hz]
  have hw_epi : ((w, chi w) : E × ℝ) ∈ {p : E × ℝ | eta p.1 ≤ (p.2 : EReal)} := by
    exact heta_le_chi w
  have hmid_raw :
      (((1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • w,
          (1 / 2 : ℝ) * rz + (1 - 1 / 2 : ℝ) * chi w) : E × ℝ) ∈
        {p : E × ℝ | eta p.1 ≤ (p.2 : EReal)} := by
    exact
      heta_convex hz_epi hw_epi (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
        (by norm_num : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ))
        (by ring : (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) = 1)
  have hmid_coord :
      (1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • w = x0 := by
    dsimp [w]
    module
  have hmid_value :
      (1 / 2 : ℝ) * rz + (1 - 1 / 2 : ℝ) * chi w = chi x0 - 1 / 2 := by
    dsimp [rz]
    ring
  have hmid_le : eta x0 ≤ ((chi x0 - 1 / 2 : ℝ) : EReal) := by
    have hmid_raw' :
        eta ((1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • w) ≤
          (((1 / 2 : ℝ) * rz + (1 - 1 / 2 : ℝ) * chi w : ℝ) : EReal) := by
      exact hmid_raw
    rw [hmid_coord, hmid_value] at hmid_raw'
    exact hmid_raw'
  have hmid_lt : ((chi x0 - 1 / 2 : ℝ) : EReal) < (chi x0 : EReal) := by
    exact_mod_cast (sub_lt_self (chi x0) (by norm_num : (0 : ℝ) < 1 / 2))
  have hx0_gt : ((chi x0 - 1 / 2 : ℝ) : EReal) < eta x0 := by
    simpa [heta_x0_eq] using hmid_lt
  exact not_lt_of_ge hmid_le hx0_gt

/-- On a finite-dimensional normed space, any subgradient of a convex
real-valued majorant at a differentiable point equals the Fréchet derivative pairing there. -/
private lemma subgradient_pairing_eq_fderiv_of_convex_differentiable
    {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {chi : E → ℝ} {x0 d : E} {p : Module.Dual ℝ E}
    (hchi_convex : ConvexOn ℝ Set.univ chi)
    (hchi_diff : DifferentiableAt ℝ chi x0)
    (hp : p ∈ ∂(fun x : E ↦ (chi x : EReal))(x0)) :
    (p d : EReal) = (fderiv ℝ chi x0 d : EReal) := by
  let chiE : E → EReal := fun x ↦ (chi x : EReal)
  have hproper : IsProperExtendedRealFunction chiE :=
    { ne_bot := by
        intro x
        simp [chiE]
      effective_domain_nonempty := ⟨x0, by simp [chiE, effective_domain]⟩ }
  have hchi_convexE : is_convex_function chiE := by
    simpa [chiE] using Function.toEReal_isConvexFunction hchi_convex
  have hx0_eff : x0 ∈ interior (effective_domain chiE) := by
    simp [chiE, effective_domain]
  have hchiE_ne_bot : ∀ x : E, chiE x ≠ ⊥ := by
    intro x
    simp [chiE]
  have hx0_fin : x0 ∈ interior (finite_domain chiE) := by
    simpa [finite_domain_eq_effective_domain hchiE_ne_bot] using hx0_eff
  have hderiv :
      HasFDerivAt (fun y ↦ (chiE y).toReal) (fderiv ℝ chi x0) x0 := by
    -- The `EReal` coercion is finite everywhere, so the Fréchet derivative is unchanged.
    simpa [chiE] using hchi_diff.hasFDerivAt
  have hp_le :
      (p d : EReal) ≤ directional_derivative chiE x0 d := by
    exact
      @subgradientPairing_leDirectionalDerivative E _ _ chiE hproper _ _
        hchi_convexE hx0_eff p hp
  have hdir :
      directional_derivative chiE x0 d = (fderiv ℝ chi x0 d : EReal) := by
    simpa [chiE] using
      directional_derivative_eq_of_mem_interior_of_hasFDerivAt
        hx0_fin hderiv d
  have hleft : p d ≤ fderiv ℝ chi x0 d := by
    rw [hdir] at hp_le
    exact EReal.coe_le_coe_iff.mp hp_le
  have hp_neg_le :
      (p (-d) : EReal) ≤ directional_derivative chiE x0 (-d) := by
    exact
      @subgradientPairing_leDirectionalDerivative E _ _ chiE hproper _ _
        hchi_convexE hx0_eff p hp
  have hdir_neg :
      directional_derivative chiE x0 (-d) = (fderiv ℝ chi x0 (-d) : EReal) := by
    simpa [chiE] using
      directional_derivative_eq_of_mem_interior_of_hasFDerivAt
        hx0_fin hderiv (-d)
  have hright : fderiv ℝ chi x0 d ≤ p d := by
    rw [hdir_neg] at hp_neg_le
    have hneg :
        -(p d) ≤ -(fderiv ℝ chi x0 d) := by
      simpa using (EReal.coe_le_coe_iff.mp hp_neg_le)
    linarith
  exact congrArg (fun t : ℝ ↦ (t : EReal)) (le_antisymm hleft hright)

/-- At a touching point, the derivative of the real majorant is
dominated by the directional derivative of the convex marginal in every direction. -/
private lemma majorantFDerivDominatedByMarginalDirectionalDerivative
    {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : E → EReal} {chi : E → ℝ} {x0 : E}
    (heta_convex : is_convex_function eta)
    (hchi_convex : ConvexOn ℝ Set.univ chi)
    (heta_le_chi : ∀ x : E, eta x ≤ (chi x : EReal))
    (heta_x0_eq : eta x0 = (chi x0 : EReal))
    (hchi_diff : DifferentiableAt ℝ chi x0) :
    ∀ d : E, fderiv ℝ chi x0 d ≤ (directional_derivative eta x0 d).toReal := by
  intro d
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x0 (x0 + d)
  let etaLine : ℝ → EReal := fun t ↦ eta (line t)
  let chiLine : ℝ → ℝ := fun t ↦ chi (line t)
  have hetaLine_le_chiLine : ∀ t : ℝ, etaLine t ≤ (chiLine t : EReal) := by
    intro t
    exact heta_le_chi (line t)
  have hcontact_line : etaLine 0 = (chiLine 0 : EReal) := by
    simpa [etaLine, chiLine, line] using heta_x0_eq
  have hne_bot_line : ∀ t : ℝ, etaLine t ≠ ⊥ :=
    fun t ↦ convex_contact_ne_bot heta_convex heta_le_chi heta_x0_eq (line t)
  have heff_univ : effective_domain etaLine = Set.univ := by
    ext t
    constructor
    · intro _
      simp
    · intro _
      exact mem_effective_domain.mpr (lt_of_le_of_lt (hetaLine_le_chiLine t) (by simp))
  have hzero_int :
      (0 : ℝ) ∈ interior (effective_domain etaLine) := by
    -- The touching real majorant forces the line restriction to stay finite from above as well.
    simpa [heff_univ] using (show (0 : ℝ) ∈ interior (Set.univ : Set ℝ) by simp)
  have hzero_fin :
      (0 : ℝ) ∈ interior (finite_domain etaLine) := by
    simpa [finite_domain_eq_effective_domain hne_bot_line] using hzero_int
  -- Local instance justification (proof-local temporary data): the real-convexity criterion and subgradient pairing bound require properness of the constructed line restriction etaLine.
  letI : IsProperExtendedRealFunction etaLine :=
    { ne_bot := hne_bot_line
      effective_domain_nonempty := ⟨0, by simpa [heff_univ]⟩ }
  have hetaLine_convex : is_convex_function etaLine := by
    have heta_eff_univ : effective_domain eta = Set.univ := by
      ext z
      constructor
      · intro _
        simp
      · intro _
        exact mem_effective_domain.mpr (lt_of_le_of_lt (heta_le_chi z) (by simp))
    have heta_toReal_convex : ConvexOn ℝ Set.univ (fun z : E ↦ (eta z).toReal) := by
      -- The touched majorant makes `eta` finite-valued everywhere, so its `toReal` restriction is
      -- globally convex.
      simpa [heta_eff_univ] using
        convexOn_toReal_of_is_convex_function heta_convex
          (fun z _ ↦ convex_contact_ne_bot heta_convex heta_le_chi heta_x0_eq z)
    have hetaLine_toReal_convex :
        ConvexOn ℝ Set.univ (fun t : ℝ ↦ (etaLine t).toReal) := by
      -- Restrict the finite-valued convex representative to the same affine line.
      simpa [etaLine] using! heta_toReal_convex.comp_affineMap line
    -- Convert the convexity of the finite-valued line restriction to extended-real convexity.
    exact (is_convex_function_iff_convexOn_toReal_of_proper etaLine).2 <| by
      simpa [heff_univ] using hetaLine_toReal_convex
  have hchiLine_convex : ConvexOn ℝ Set.univ chiLine := by
    -- Restrict the real majorant to the same line.
    simpa [chiLine, line] using! hchi_convex.comp_affineMap line
  obtain ⟨p, hp_eta⟩ :=
    subdifferential_nonempty_at_interior_point etaLine 0 hetaLine_convex hzero_int
  have hp_chi : p ∈ ∂(fun t : ℝ ↦ (chiLine t : EReal))(0) := by
    -- The same affine support that holds for the marginal also supports the touching majorant.
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hp_eta ⊢
    constructor
    · simp [chiLine, effective_domain]
    · intro t ht
      have ht_eta : t ∈ effective_domain etaLine := by
        simpa [heff_univ]
      calc
        (chiLine t : EReal) ≥ etaLine t := hetaLine_le_chiLine t
        _ ≥ etaLine 0 + (p (t - 0) : EReal) := hp_eta.2 t ht_eta
        _ = (chiLine 0 : EReal) + (p (t - 0) : EReal) := by
              rw [hcontact_line]
  have hp_le_dir :
      (p 1 : EReal) ≤ directional_derivative etaLine 0 1 := by
    -- A subgradient pairing is always bounded by the directional derivative at an interior point.
    exact
      subgradientPairing_leDirectionalDerivative
        hetaLine_convex hzero_int hp_eta
  have hchiLine_deriv :
      HasDerivAt chiLine (fderiv ℝ chi x0 d) 0 := by
    have hbase : HasFDerivAt chi (fderiv ℝ chi x0) (line 0) := by
      simpa [line] using hchi_diff.hasFDerivAt
    have hline_deriv : HasDerivAt line d 0 := by
      simpa [line] using
        (show HasDerivAt (AffineMap.lineMap x0 (x0 + d)) ((x0 + d) - x0) (0 : ℝ) from
          AffineMap.hasDerivAt_lineMap)
    -- Differentiate the majorant once along the chosen affine line.
    simpa [chiLine, line] using! HasFDerivAt.comp_hasDerivAt 0 hbase hline_deriv
  have hchiLine_diff : DifferentiableAt ℝ chiLine 0 :=
    hchiLine_deriv.differentiableAt
  have hp_eq_fderiv :
      (p 1 : EReal) = (fderiv ℝ chiLine 0 1 : EReal) := by
    -- On the real line, the touching majorant has singleton subdifferential at the base point.
    exact
      subgradient_pairing_eq_fderiv_of_convex_differentiable
        hchiLine_convex hchiLine_diff hp_chi
  have hdir_line_real :
      directional_derivative etaLine 0 1 =
        (((directional_derivative etaLine 0 1).toReal : ℝ) : EReal) := by
    rcases
        exists_real_has_directional_derivative_at_of_convex_interior_point
          (f := etaLine) (x := (0 : ℝ)) (d := (1 : ℝ)) hetaLine_convex hzero_fin with
      ⟨ℓ, hℓ⟩
    rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
    simp
  have hline_fderiv :
      fderiv ℝ chiLine 0 1 = fderiv ℝ chi x0 d := by
    -- Evaluate the one-dimensional Fréchet derivative on the unit direction.
    simpa using hchiLine_deriv.deriv
  have hline_directional :
      directional_derivative etaLine 0 1 = directional_derivative eta x0 d := by
    -- Normalizing the line restriction recovers the original directional derivative.
    simp [directional_derivative, etaLine, line, AffineMap.lineMap_apply_module', add_comm]
  have hbound_line :
      (fderiv ℝ chiLine 0 1 : EReal) ≤
        (((directional_derivative etaLine 0 1).toReal : ℝ) : EReal) := by
    calc
      (fderiv ℝ chiLine 0 1 : EReal) = (p 1 : EReal) := by rw [hp_eq_fderiv]
      _ ≤ directional_derivative etaLine 0 1 := hp_le_dir
      _ = (((directional_derivative etaLine 0 1).toReal : ℝ) : EReal) := hdir_line_real
  have hbound_real :
      fderiv ℝ chiLine 0 1 ≤ (directional_derivative etaLine 0 1).toReal := by
    exact EReal.coe_le_coe_iff.mp hbound_line
  -- Translate the scalar line estimate back to the ambient direction `d`.
  simpa [hline_fderiv, hline_directional] using hbound_real

/-- If a convex extended-real marginal touches a convex differentiable
real majorant at `x0`, then the derivative of that majorant supports the marginal at any fixed
competitor whose marginal value is not `-∞`. -/
lemma convex_contact_support_at_fixed_point_of_differentiable_majorant
    {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : E → EReal} {chi : E → ℝ} {x0 y : E}
    (heta_convex : is_convex_function eta)
    (hchi_convex : ConvexOn ℝ Set.univ chi)
    (heta_le_chi : ∀ x : E, eta x ≤ (chi x : EReal))
    (heta_x0_eq : eta x0 = (chi x0 : EReal))
    (hy_ne_bot : eta y ≠ ⊥)
    (hchi_diff : DifferentiableAt ℝ chi x0) :
    eta y ≥ eta x0 + (fderiv ℝ chi x0 (y - x0) : EReal) := by
  have hne_bot : ∀ z : E, eta z ≠ ⊥ :=
    convex_contact_ne_bot heta_convex heta_le_chi heta_x0_eq
  have hx0_int : x0 ∈ interior (effective_domain eta) := by
    -- The touching majorant makes the whole effective domain equal to `Set.univ`.
    have heff_univ : effective_domain eta = Set.univ := by
      ext z
      constructor
      · intro _
        simp
      · intro _
        exact mem_effective_domain.mpr (lt_of_le_of_lt (heta_le_chi z) (by simp))
    simpa [heff_univ] using (show x0 ∈ interior (Set.univ : Set E) by simp)
  have hx0_fin : x0 ∈ interior (finite_domain eta) := by
    simpa [finite_domain_eq_effective_domain hne_bot] using hx0_int
  have hy_eff : y ∈ effective_domain eta := by
    have hy_ne_top : eta y ≠ ⊤ := by
      exact ne_of_lt (lt_of_le_of_lt (heta_le_chi y) (by simp))
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hy_ne_top)
  have hsecant :
      eta y ≥ eta x0 + directional_derivative eta x0 (y - x0) := by
    -- Apply the convex secant inequality at the touched point.
    exact
      value_ge_value_add_directional_derivative_of_mem_effective_domain
        eta x0 y heta_convex hne_bot hx0_int hy_eff
  have hdir_real :
      directional_derivative eta x0 (y - x0) =
        (((directional_derivative eta x0 (y - x0)).toReal : ℝ) : EReal) := by
    rcases
        exists_real_has_directional_derivative_at_of_convex_interior_point
          (f := eta) (x := x0) (d := y - x0) heta_convex hx0_fin with
      ⟨ℓ, hℓ⟩
    rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
    simp
  have hdir_bound_real :
      fderiv ℝ chi x0 (y - x0) ≤ (directional_derivative eta x0 (y - x0)).toReal :=
    majorantFDerivDominatedByMarginalDirectionalDerivative
      heta_convex hchi_convex heta_le_chi heta_x0_eq hchi_diff (y - x0)
  have hdir_bound :
      (fderiv ℝ chi x0 (y - x0) : EReal) ≤
        directional_derivative eta x0 (y - x0) := by
    rw [hdir_real]
    exact_mod_cast hdir_bound_real
  have hadd :
      eta x0 + (fderiv ℝ chi x0 (y - x0) : EReal) ≤
        eta x0 + directional_derivative eta x0 (y - x0) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_left hdir_bound (eta x0)
  -- Replace the directional derivative in the secant inequality by the derivative of the
  -- touching majorant.
  exact le_trans hadd hsecant

/-- The generic product-space bridge from an active-slice subgradient
and a zero inactive-slice subgradient to full pair support is false without extra structure. The
convex split objective `H(x, v) = |x - v|` at `(0, 0)` has active-slice subgradient `id`,
inactive-slice subgradient `0`, but the claimed pair-support inequality fails at `(1, 1)`. -/
private lemma pair_support_of_active_and_zero_inactive_subgradients_counterexample :
    let h : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    let q : ℝ → EReal := fun _ ↦ 0
    ConvexOn ℝ Set.univ h ∧
      is_subgradient_at
        (fun x : ℝ ↦ (((h (x, 0) : ℝ) : EReal)))
        0
        (LinearMap.id : Module.Dual ℝ ℝ) ∧
      (0 : Module.Dual ℝ ℝ) ∈
        subdifferential (fun v : ℝ ↦ (((h (0, v) : ℝ) : EReal)) + q v) 0 ∧
      ¬
        (∀ y v : ℝ,
          (((h (y, v) : ℝ) : EReal)) + q v ≥
            ((((h (0, 0) : ℝ) : EReal)) + q 0) +
              (((LinearMap.id : Module.Dual ℝ ℝ) (y - 0) : ℝ) : EReal)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · let phi : ℝ × ℝ →ᵃ[ℝ] ℝ :=
        (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap +
          AffineMap.const ℝ (ℝ × ℝ) 0
    have hphi : (fun p : ℝ × ℝ ↦ phi p) = fun p ↦ p.1 - p.2 := by
      funext p
      simp [phi]
    simpa [hphi, Real.norm_eq_abs] using!
      (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : ℝ → ℝ)).comp_affineMap phi
  · rw [is_subgradient_at_coe_iff]
    intro y
    simpa [Real.norm_eq_abs] using (le_abs_self y)
  · rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    constructor
    · simp [effective_domain]
    · intro v hv
      simpa [Real.norm_eq_abs] using (show (0 : ℝ) ≤ ‖v‖ by exact norm_nonneg v)
  · intro hforall
    have hbad := hforall 1 1
    norm_num at hbad
    exact (by norm_num : ¬ ((1 : EReal) ≤ 0)) hbad

/-- For a jointly convex split objective with a finite attained inactive fiber, the
Fréchet derivative of the active slice supports the inactive marginal at a competitor where the
marginal is above bottom. -/
lemma attained_inactive_marginal_support_of_joint_convex_split_objective
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {q : V → EReal} {x0 y : E} {v0 : V}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hq_ne_bot : ∀ v : V, q v ≠ ⊥)
    (hq_convex : is_convex_function q)
    (hslice_diff : DifferentiableAt ℝ (fun z : E ↦ h (z, v0)) x0)
    (hv0_mem :
      v0 ∈ effective_domain (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v))
    (hattained :
      sInf (Set.range (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v)) =
        (((h (x0, v0) : ℝ) : EReal)) + q v0)
    (hmin :
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0)
    (hy_ne_bot :
      let eta : E → EReal :=
        fun x ↦ sInf (Set.range (fun v : V ↦ (((h (x, v) : ℝ) : EReal)) + q v))
      eta y ≠ ⊥) :
    let eta : E → EReal :=
      fun x ↦ sInf (Set.range (fun v : V ↦ (((h (x, v) : ℝ) : EReal)) + q v))
    eta y ≥
      eta x0 + (fderiv ℝ (fun z : E ↦ h (z, v0)) x0 (y - x0) : EReal) := by
  let eta : E → EReal :=
    fun x ↦ sInf (Set.range (fun v : V ↦ (((h (x, v) : ℝ) : EReal)) + q v))
  let chi : E → ℝ := fun z ↦ h (z, v0) + (q v0).toReal
  have hqv0_ne_top : q v0 ≠ ⊤ := by
    intro htop
    have hsum_top :
        (((h (x0, v0) : ℝ) : EReal)) + q v0 = ⊤ := by
      rw [htop, add_comm, EReal.top_add_of_ne_bot (by simp)]
    exact (mem_effective_domain.mp hv0_mem).ne hsum_top
  have hqv0_coe : (((q v0).toReal : ℝ) : EReal) = q v0 := by
    exact EReal.coe_toReal hqv0_ne_top (hq_ne_bot v0)
  have heta_convex : is_convex_function eta := by
    -- The inactive marginal is convex because the split objective is jointly convex.
    exact inactive_split_marginal_is_convex_function hh_convex hq_ne_bot hq_convex
  have hchi_convex : ConvexOn ℝ Set.univ chi := by
    let phi : E →ᵃ[ℝ] E × V :=
      (LinearMap.inl ℝ E V).toAffineMap + AffineMap.const ℝ E (0, v0)
    have hphi : (fun z ↦ phi z) = fun z : E ↦ (z, v0) := by
      funext z
      simp [phi]
    have hslice_convex : ConvexOn ℝ Set.univ (fun z : E ↦ h (z, v0)) := by
      -- Restrict the joint smooth term to the active slice through `v0`.
      simpa [Function.comp, hphi] using! hh_convex.comp_affineMap phi
    -- Adding the frozen inactive constant preserves convexity of the touching majorant.
    simpa [chi] using! hslice_convex.add_const (q v0).toReal
  have heta_le_chi : ∀ x : E, eta x ≤ (chi x : EReal) := by
    intro x
    calc
      eta x ≤ (((h (x, v0) : ℝ) : EReal)) + q v0 :=
        inactive_split_marginal_le_frozen_slice_value
      _ = (chi x : EReal) := by
            simp [chi, hqv0_coe, add_assoc, add_left_comm, add_comm]
  have hcontact : eta x0 = (chi x0 : EReal) := by
    -- At `x0`, the chosen inactive witness `v0` attains the marginal infimum.
    simpa [eta, chi, hqv0_coe, add_assoc, add_left_comm, add_comm] using hattained
  have hy_ne_bot' : eta y ≠ ⊥ := by
    simpa [eta] using hy_ne_bot
  have hsupport :
      eta y ≥ eta x0 + (fderiv ℝ chi x0 (y - x0) : EReal) := by
    exact
      convex_contact_support_at_fixed_point_of_differentiable_majorant
        heta_convex
        hchi_convex
        heta_le_chi
        hcontact
        hy_ne_bot'
        (by simpa [chi] using hslice_diff)
  have hchi_fderiv :
      fderiv ℝ chi x0 (y - x0) =
        fderiv ℝ (fun z : E ↦ h (z, v0)) x0 (y - x0) := by
    simp [chi]
  -- Apply the generic touched-majorant support theorem to the inactive marginal and the frozen
  -- active slice through `v0`.
  simpa [eta, hchi_fderiv] using hsupport

end
