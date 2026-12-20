/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.SecondProxObjective
public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Convex.Subdifferential.InnerProductAffine
import ReasLib.Analysis.Convex.Subdifferential.Optimality
import ReasLib.Analysis.Convex.SubdifferentialSum
import ReasLib.Optimization.Problems.CompositeMinimizer

/-!
# Optimality for the linearized second-prox objective

Expanding the Bregman distance in the second-prox objective gives the sum of
the penalty, the real part of the potential, and the linear term from the
gradient at the base point, up to an additive constant. When the intrinsic
interiors of the two effective domains meet, a minimizer of the objective
lies in the potential's subdifferential domain. Under the differentiability
hypotheses, the base-point gradient minus the minimizer gradient represents
a subgradient of the penalty, giving a variational inequality on its effective
domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

@[expose] public section

noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ψ ω : E → EReal} {a b : E}

/-- The linearized second-prox objective obtained by removing the base-point constant from the Bregman term. -/
def linearizedSecondProxObjective (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦ ψ x + ((ω x).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x : ℝ)

/-- The affine perturbation of an extended-real penalty by the negative gradient functional at `b`. -/
def affinePerturbedPenalty (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦ ψ x + (((-inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x : ℝ)) : EReal)

namespace SecondProxObjective

/-- The second-prox objective equals its linearization up to an `x`-independent constant. -/
lemma eq_linearized_add_const
    (ψ ω : E → EReal) (b x : E) :
    secondProxObjective ψ ω b x =
      linearizedSecondProxObjective ψ ω b x +
        (((inner ℝ (∇ (fun z ↦ (ω z).toReal) b) b - (ω b).toReal : ℝ)) : EReal) := by
  rw [SecondProxObjective.apply, bregmanDistance_def, linearizedSecondProxObjective]
  have hreal :
      (ω x).toReal - (ω b).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) (x - b) =
        ((ω x).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x) +
          (inner ℝ (∇ (fun z ↦ (ω z).toReal) b) b - (ω b).toReal) := by
    rw [inner_sub_right]
    ring
  rw [hreal, EReal.coe_add]
  simp [add_left_comm, add_comm]

/-- A minimizer of the second-prox objective is a minimizer of the linearized objective. -/
lemma isMinOn_linearized
    (ψ ω : E → EReal) (b a : E)
    (ha : IsMinOn (secondProxObjective ψ ω b) Set.univ a) :
    IsMinOn (linearizedSecondProxObjective ψ ω b) Set.univ a := by
  rw [isMinOn_univ_iff] at ha ⊢
  intro x
  have hax := ha x
  rw [eq_linearized_add_const, eq_linearized_add_const] at hax
  exact ((EReal.addLECancellable_coe _).add_le_add_iff_right).mp hax

end SecondProxObjective

namespace AffinePerturbedPenalty

/-- Adding the finite affine perturbation preserves the effective domain. -/
lemma effectiveDomain
    (ψ ω : E → EReal) (b : E) :
    effective_domain (affinePerturbedPenalty ψ ω b) = effective_domain ψ := by
  ext x
  constructor
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    by_contra hψx
    have hψx_top : ψ x = ⊤ := le_antisymm le_top (not_lt.mp hψx)
    have hsum_top : affinePerturbedPenalty ψ ω b x = ⊤ := by
      rw [affinePerturbedPenalty, hψx_top]
      exact EReal.top_add_of_ne_bot
        (EReal.coe_ne_bot (-inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x))
    exact (ne_of_lt hx) hsum_top
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    simpa [affinePerturbedPenalty] using!
      EReal.add_lt_top (ne_of_lt hx) (EReal.coe_ne_top _)

/-- The affine-perturbed penalty is proper whenever the original penalty is proper. -/
lemma proper
    (ψ ω : E → EReal) (b : E)
    (hψ_proper : IsProperExtendedRealFunction ψ) :
    IsProperExtendedRealFunction (affinePerturbedPenalty ψ ω b) := by
  constructor
  · intro x
    exact EReal.add_ne_bot_iff.mpr
      ⟨hψ_proper.ne_bot x, EReal.coe_ne_bot _⟩
  · rcases hψ_proper.effective_domain_nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa [effectiveDomain ψ ω b] using hx

end AffinePerturbedPenalty

namespace LinearizedSecondProxObjective

/-- The linearized objective is the affine perturbation plus the finite `toReal` potential term. -/
lemma eq_affinePerturbed_add_toReal
    (ψ ω : E → EReal) (b x : E) :
    linearizedSecondProxObjective ψ ω b x =
      affinePerturbedPenalty ψ ω b x + (ω x).toReal := by
  rw [linearizedSecondProxObjective, affinePerturbedPenalty]
  have hreal :
      (ω x).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x =
        (-inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x) + (ω x).toReal := by
    ring
  rw [hreal, EReal.coe_add]
  simp [add_left_comm, add_comm]

/-- Adding the finite linearized term preserves the effective domain. -/
lemma effectiveDomain
    (ψ ω : E → EReal) (b : E) :
    effective_domain (linearizedSecondProxObjective ψ ω b) = effective_domain ψ := by
  ext x
  constructor
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    by_contra hψx
    have hψx_top : ψ x = ⊤ := le_antisymm le_top (not_lt.mp hψx)
    have hlin_top : linearizedSecondProxObjective ψ ω b x = ⊤ := by
      rw [linearizedSecondProxObjective, hψx_top]
      simpa using EReal.top_add_of_ne_bot
        (EReal.coe_ne_bot ((ω x).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x))
    exact (ne_of_lt hx) hlin_top
  · intro hx
    rw [mem_effective_domain] at hx ⊢
    simpa [linearizedSecondProxObjective] using!
      EReal.add_lt_top (ne_of_lt hx) (EReal.coe_ne_top _)

/-- Under the Bregman-potential domain hypothesis, the linearized objective is the affine penalty plus `ω`. -/
lemma eq_affinePerturbed_add
    (ψ ω : E → EReal) (b : E) {σ : ℝ}
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ) :
    linearizedSecondProxObjective ψ ω b =
      fun x ↦ affinePerturbedPenalty ψ ω b x + ω x := by
  funext x
  by_cases hx : x ∈ effective_domain ψ
  · have hxω : x ∈ effective_domain ω := hω.subset_effective_domain hx
    have hω_value : ((((ω x).toReal : ℝ) : EReal)) = ω x :=
      EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxω)) (hω.ne_bot x)
    rw [eq_affinePerturbed_add_toReal, hω_value]
  · have hlin_top : linearizedSecondProxObjective ψ ω b x = ⊤ := by
      have hxlin : x ∉ effective_domain (linearizedSecondProxObjective ψ ω b) := by
        simpa [effectiveDomain ψ ω b] using hx
      exact le_antisymm le_top (not_lt.mp hxlin)
    have haff_top : affinePerturbedPenalty ψ ω b x = ⊤ := by
      have hxa : x ∉ effective_domain (affinePerturbedPenalty ψ ω b) := by
        simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hx
      exact le_antisymm le_top (not_lt.mp hxa)
    rw [hlin_top, haff_top]
    simpa [add_comm] using (EReal.top_add_of_ne_bot (hω.ne_bot x)).symm

end LinearizedSecondProxObjective

end

open Filter
open InnerProductSpace (toDualMap)
open scoped Pointwise Topology

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ψ ω : E → EReal} {σ : ℝ} {a b : E}

namespace AffinePerturbedPenalty

/-- The affine-perturbed penalty is convex if the original penalty is proper and convex. -/
theorem isConvex
    (hψ_proper : IsProperExtendedRealFunction ψ)
    (hψConvex : is_convex_function ψ) :
    is_convex_function (affinePerturbedPenalty ψ ω b) := by
  let aω : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (-∇ (fun z ↦ (ω z).toReal) b)
  have hlinearConvex : ConvexOn ℝ Set.univ (fun x : E ↦ aω x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hαβ
    refine le_of_eq ?_
    simp [smul_eq_mul, map_add]
  have hlinearConvexEReal :
      is_convex_function (fun x : E ↦ ((aω x : ℝ) : EReal)) :=
    Function.toEReal_isConvexFunction hlinearConvex
  have hlinearNeBot : ∀ x : E, ((aω x : ℝ) : EReal) ≠ ⊥ := by
    intro x
    simp
  have hsumConvex :=
    is_convex_function_pointwise_add
      hψConvex hlinearConvexEReal hψ_proper.ne_bot hlinearNeBot
  simpa [affinePerturbedPenalty, aω, Pi.add_apply,
    InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hsumConvex

end AffinePerturbedPenalty

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ψ ω : E → EReal} {σ : ℝ} {a b : E}
variable (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
variable (hω_diff : ∀ x ∈ subdifferential_domain ω,
  DifferentiableAt ℝ (fun z ↦ (ω z).toReal) x)
variable (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_convex : is_convex_function ψ)
variable (hb : b ∈ subdifferential_domain ω)
variable (ha : IsMinOn (secondProxObjective ψ ω b) Set.univ a)

include hω hω_diff hψ_proper hb ha
include hψ_convex

namespace SecondProxObjective

omit hω_diff hb in
/-- A second-prox minimizer of a proper convex penalty belongs to the penalty's effective
domain and the Bregman potential's subdifferential domain when their intrinsic interiors
intersect. No ambient differentiability or base-point domain premise is needed. -/
theorem minimizer_mem_domains
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    a ∈ effective_domain ψ ∩ subdifferential_domain ω := by
  have hlin :
      IsMinOn (linearizedSecondProxObjective ψ ω b) Set.univ a :=
    SecondProxObjective.isMinOn_linearized ψ ω b a ha
  have hωAff :
      IsBregmanPotentialOn ω (effective_domain (affinePerturbedPenalty ψ ω b)) σ := by
    simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hω
  have hqualAff :
      (intrinsicInterior ℝ (effective_domain (affinePerturbedPenalty ψ ω b)) ∩
          intrinsicInterior ℝ (effective_domain ω)).Nonempty := by
    simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hqual
  have hcomp :
      IsMinOn (fun x ↦ affinePerturbedPenalty ψ ω b x + ω x) Set.univ a := by
    -- Normalize the second-prox objective to the affine-perturbed composite sum.
    simpa [LinearizedSecondProxObjective.eq_affinePerturbed_add ψ ω b hω] using hlin
  have hdomains :
      a ∈ effective_domain (affinePerturbedPenalty ψ ω b) ∩ subdifferential_domain ω :=
    composite_minimizer_mem_domains hωAff
      (AffinePerturbedPenalty.proper ψ ω b hψ_proper)
      (AffinePerturbedPenalty.isConvex
        (ψ := ψ) (ω := ω) (b := b) hψ_proper hψ_convex) hqualAff hcomp
  -- Undo the affine-perturbation domain normalization.
  simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hdomains

omit hω_diff hb in
/-- A minimizer of the linearized composite objective admits a split into two subgradients
summing to zero when the penalty is proper and convex and the effective domains share an
intrinsic-interior point. -/
private theorem existsZeroSplitSubgradientOfAffinePerturbedCompositeMinimizer
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    ∃ ηψ ηω : Module.Dual ℝ E,
      ηψ ∈ ∂ (affinePerturbedPenalty ψ ω b)(a) ∧
      ηω ∈ ∂ω(a) ∧
      ηψ + ηω = (0 : Module.Dual ℝ E) := by
  let hψAff := AffinePerturbedPenalty.proper ψ ω b hψ_proper
  have hlin :
      IsMinOn (linearizedSecondProxObjective ψ ω b) Set.univ a :=
    SecondProxObjective.isMinOn_linearized ψ ω b a ha
  have hωAff :
      IsBregmanPotentialOn ω (effective_domain (affinePerturbedPenalty ψ ω b)) σ := by
    simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hω
  have hqualAff :
      (intrinsicInterior ℝ (effective_domain (affinePerturbedPenalty ψ ω b)) ∩
          intrinsicInterior ℝ (effective_domain ω)).Nonempty := by
    simpa [AffinePerturbedPenalty.effectiveDomain ψ ω b] using hqual
  have hcomp :
      IsMinOn (fun x ↦ affinePerturbedPenalty ψ ω b x + ω x) Set.univ a := by
    -- Normalize the second-prox objective to the affine-perturbed composite sum.
    simpa [LinearizedSecondProxObjective.eq_affinePerturbed_add ψ ω b hω] using hlin
  have hcompDom :
      (effective_domain (fun x ↦ affinePerturbedPenalty ψ ω b x + ω x)).Nonempty := by
    rcases hψAff.effective_domain_nonempty with ⟨x, hxAff⟩
    have hxω : x ∈ effective_domain ω := hωAff.subset_effective_domain hxAff
    refine ⟨x, ?_⟩
    exact mem_effective_domain.mpr <|
      EReal.add_lt_top (ne_of_lt (mem_effective_domain.mp hxAff))
        (ne_of_lt (mem_effective_domain.mp hxω))
  have hzero :
      (0 : Module.Dual ℝ E) ∈
        ∂ (fun x ↦ affinePerturbedPenalty ψ ω b x + ω x)(a) := by
    -- Fermat converts global minimality of the normalized objective into a zero subgradient.
    exact
      (isMinOn_univ_iff_zero_mem_subdifferential
        (f := fun x ↦ affinePerturbedPenalty ψ ω b x + ω x) hcompDom).mp hcomp
  have hsum := Subdifferential.add_eq_of_intrinsicInterior
    (affinePerturbedPenalty ψ ω b) ω a
    hψAff.ne_bot hω.ne_bot
    (AffinePerturbedPenalty.isConvex (ω := ω) (b := b) hψ_proper hψ_convex)
    hω.convex hqualAff
  have hzeroSplit :
      (0 : Module.Dual ℝ E) ∈
        ∂ (affinePerturbedPenalty ψ ω b)(a) + ∂ω(a) := by
    rw [← hsum]
    exact hzero
  rw [Set.mem_add] at hzeroSplit
  rcases hzeroSplit with ⟨ηψ, hηψ, ηω, hηω, hsum⟩
  exact ⟨ηψ, ηω, hηψ, hηω, hsum⟩

omit hω hω_diff hψ_proper hψ_convex hb ha in
/-- Adding the base-gradient functional to a subgradient of the affine-perturbed penalty
recovers a subgradient of the original penalty. -/
private theorem memSubdifferential_of_memAffinePerturbedPenaltySubdifferential
    {η : Module.Dual ℝ E}
    (hη : η ∈ ∂(affinePerturbedPenalty ψ ω b)(a)) :
    η + (toDualMap ℝ E (∇ (fun z ↦ (ω z).toReal) b) : Module.Dual ℝ E) ∈ ∂ ψ(a) := by
  let g := ∇ (fun z ↦ (ω z).toReal) b
  have htilt : affinePerturbedPenalty ψ ω b =
      fun y ↦ ((inner ℝ (-g) y : ℝ) : EReal) + ψ y := by
    funext y
    simp [affinePerturbedPenalty, g, inner_neg_left, add_comm]
  have hdual : (toDualMap ℝ E (-g) : Module.Dual ℝ E) =
      -(toDualMap ℝ E g : Module.Dual ℝ E) := by
    ext y
    change inner ℝ (-g) y = -inner ℝ g y
    exact inner_neg_left _ _
  rw [htilt] at hη
  have h := (InnerProductAffine.mem_subdifferential_perturbation_iff ψ (-g) a η).mp hη
  simpa only [hdual, sub_neg_eq_add, g] using h

omit hψ_proper hψ_convex hb ha in
/-- At a subdifferentiable point where the potential's real part is differentiable, its
subgradient pairing along a displacement toward the penalty's effective domain is bounded above
by the gradient pairing. -/
private theorem omegaSubgradientPairing_le_gradientPairing_onEffectiveDomain
    {ηω : Module.Dual ℝ E}
    (haω : a ∈ subdifferential_domain ω)
    (hηω : ηω ∈ ∂ω(a)) (u : E) (hu : u ∈ effective_domain ψ) :
    ηω (u - a) ≤ inner ℝ (∇ (fun z ↦ (ω z).toReal) a) (u - a) := by
  let line : ℝ → E := fun t ↦ (1 - t) • a + t • u
  have haEff : a ∈ effective_domain ω :=
    subdifferential_domain_subset_effective_domain haω
  have huω : u ∈ effective_domain ω := hω.subset_effective_domain hu
  have hlineDeriv :
      HasLineDerivAt ℝ (fun z ↦ (ω z).toReal)
        (inner ℝ (∇ (fun z ↦ (ω z).toReal) a) (u - a)) a (u - a) := by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
      (hω_diff a haω).hasGradientAt.hasFDerivAt.hasLineDerivAt (u - a)
  have hquotTendsto :
      Tendsto (fun t : ℝ ↦ ((ω (line t)).toReal - (ω a).toReal) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ (∇ (fun z ↦ (ω z).toReal) a) (u - a))) := by
    simpa [line, sub_eq_add_neg, add_smul, smul_sub, add_comm, add_left_comm, add_assoc,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hlineDeriv.tendsto_slope_zero_right
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ))
  have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := by
    simpa [Set.mem_Iio] using!
      (show Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) from
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hpointwise :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ηω (u - a) ≤ ((ω (line t)).toReal - (ω a).toReal) / t := by
    filter_upwards [hpos, hlt1] with t htpos ht1
    have hlineω : line t ∈ effective_domain ω := by
      have hseg :
          t • u + (1 - t) • a ∈ effective_domain ω :=
        combo_mem_effective_domain_of_is_convex_function hω.convex huω haEff
          ⟨htpos.le, ht1.le⟩
      simpa [line, add_comm, add_left_comm, add_assoc] using hseg
    have hsub_t :
        ηω (line t - a) ≤ (ω (line t)).toReal - (ω a).toReal :=
      subgradient_eval_le_toReal_sub ω a (line t)
        (fun z _ ↦ hω.ne_bot z) haEff hlineω hηω
    have hline_sub : line t - a = t • (u - a) := by
      dsimp [line]
      calc
        ((1 - t) • a + t • u) - a
            = ((1 - t) • a + t • u) + (-1 : ℝ) • a := by
                simp [sub_eq_add_neg]
        _ = t • (u - a) := by
                simp [sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
                abel_nf
    rw [hline_sub, map_smul, smul_eq_mul] at hsub_t
    exact (le_div_iff₀ htpos).2 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsub_t)
  -- Pass the one-sided subgradient bound to the right-limit and identify the derivative.
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hquotTendsto hpointwise

/-- With properness, convexity, the intrinsic-interior qualification, and ambient
differentiability of the Bregman potential's real part on its subdifferential domain, the
gradient difference paired with a feasible displacement from a second-prox minimizer is
bounded above by the corresponding penalty difference. Both base point and minimizer are
in the potential's subdifferential domain. -/
theorem optimality_ineq
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (haω : a ∈ subdifferential_domain ω) (u : E) (hu : u ∈ effective_domain ψ) :
    inner ℝ
      (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) (u - a) ≤
      ψ u - ψ a := by
  let gb : Module.Dual ℝ E :=
    toDualMap ℝ E (∇ (fun z ↦ (ω z).toReal) b)
  have haψ : a ∈ effective_domain ψ :=
    (minimizer_mem_domains hω hψ_proper hψ_convex ha hqual).1
  obtain ⟨ηψ, ηω, hηψ, hηω, hsum⟩ :=
    existsZeroSplitSubgradientOfAffinePerturbedCompositeMinimizer
      (hω := hω) (hψ_proper := hψ_proper) (hψ_convex := hψ_convex) (ha := ha) hqual
  have hψSub :
      ηψ + gb ∈ ∂ ψ(a) :=
    memSubdifferential_of_memAffinePerturbedPenaltySubdifferential
      (ψ := ψ) (ω := ω) (b := b) hηψ
  have hsumEval : ηψ (u - a) + ηω (u - a) = 0 := by
    simpa [Pi.add_apply] using congrArg (fun ξ : Module.Dual ℝ E ↦ ξ (u - a)) hsum
  have hpsi_real :
      inner ℝ (∇ (fun z ↦ (ω z).toReal) b) (u - a) - ηω (u - a) ≤
        (ψ u).toReal - (ψ a).toReal := by
    have hsub :=
      subgradient_eval_le_toReal_sub ψ a u
        (fun z _ ↦ hψ_proper.ne_bot z) haψ hu hψSub
    have hsub' :
        ηψ (u - a) + inner ℝ (∇ (fun z ↦ (ω z).toReal) b) (u - a) ≤
          (ψ u).toReal - (ψ a).toReal := by
      simpa [gb, Pi.add_apply, InnerProductSpace.toDualMap_apply_apply] using hsub
    have hsumEval' : ηψ (u - a) = -ηω (u - a) := by
      linarith
    rw [hsumEval'] at hsub'
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub'
  have hωpair :
      ηω (u - a) ≤
        inner ℝ (∇ (fun z ↦ (ω z).toReal) a) (u - a) :=
    omegaSubgradientPairing_le_gradientPairing_onEffectiveDomain
      (hω := hω) (hω_diff := hω_diff) haω hηω u hu
  have hfinal_real :
      inner ℝ (∇ (fun x ↦ (ω x).toReal) b) (u - a) -
          inner ℝ (∇ (fun x ↦ (ω x).toReal) a) (u - a) ≤
        (ψ u).toReal - (ψ a).toReal := by
    linarith
  have hfinal_real' :
      inner ℝ
        (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) (u - a) ≤
        (ψ u).toReal - (ψ a).toReal := by
    simpa [inner_sub_left] using hfinal_real
  have hu_top : ψ u ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hu)
  have ha_top : ψ a ≠ ⊤ := ne_of_lt (mem_effective_domain.mp haψ)
  have hu_eq : ψ u = (((ψ u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hu_top (hψ_proper.ne_bot u)).symm
  have ha_eq : ψ a = (((ψ a).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal ha_top (hψ_proper.ne_bot a)).symm
  have hfinal_ereal :
      (((inner ℝ
          (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) (u - a)) : ℝ) :
          EReal) ≤
        (((ψ u).toReal : ℝ) : EReal) - (((ψ a).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_sub] using (EReal.coe_le_coe hfinal_real')
  rw [hu_eq, ha_eq]
  exact hfinal_ereal

omit hω_diff hb in
/-- A second-prox minimizer of a proper convex penalty lies in the Bregman potential's
subdifferential domain when the two effective domains share an intrinsic-interior point. -/
theorem minimizer_mem_subdifferential_domain
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    a ∈ subdifferential_domain ω :=
  (minimizer_mem_domains hω hψ_proper hψ_convex ha hqual).2

/-- For a proper convex penalty and a Bregman potential with differentiable real part on its
subdifferential domain, the intrinsic-interior qualification gives both subdifferentiability
of the potential at the second-prox minimizer and the variational inequality throughout
the penalty's effective domain. The base point is in the potential's subdifferential domain. -/
theorem minimizer_spec
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    a ∈ subdifferential_domain ω ∧
      ∀ u ∈ effective_domain ψ,
        inner ℝ
          (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) (u - a) ≤
          ψ u - ψ a := by
  have haω :=
    minimizer_mem_subdifferential_domain hω hψ_proper hψ_convex ha hqual
  constructor
  · exact haω
  · intro u hu
    exact optimality_ineq hω hω_diff hψ_proper hψ_convex hb ha hqual haω u hu

/-- For a proper convex penalty under the intrinsic-interior qualification, the additive
second-prox inequality bounds the penalty value at a feasible point below by its value at
the minimizer plus the gradient-difference pairing. The base point and the minimizer lie in
the subdifferential domain of the Bregman potential, where its real part is differentiable. -/
theorem optimality_add
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (haω : a ∈ subdifferential_domain ω) (u : E) (hu : u ∈ effective_domain ψ) :
    inner ℝ
      (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) (u - a) +
      ψ a ≤ ψ u := by
  apply (EReal.le_sub_iff_add_le
    (.inl (hψ_proper.ne_bot a))
    (.inl (mem_effective_domain.mp
      (minimizer_mem_effective_domain hψ_proper ha)).ne)).1
  exact optimality_ineq hω hω_diff hψ_proper hψ_convex hb ha hqual haω u hu

/-- For a proper convex penalty and a Bregman potential with differentiable real part on its
subdifferential domain, the intrinsic-interior qualification gives a penalty subgradient at
the second-prox minimizer represented by the base gradient minus the minimizer gradient.
The base point and the minimizer lie in the potential's subdifferential domain. -/
theorem gradient_mem_subdifferential
    (hqual : (intrinsicInterior ℝ (effective_domain ψ) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (haω : a ∈ subdifferential_domain ω) :
    (toDualMap ℝ E
      (∇ (fun x ↦ (ω x).toReal) b - ∇ (fun x ↦ (ω x).toReal) a) : Module.Dual ℝ E) ∈
      ∂ ψ(a) := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨minimizer_mem_effective_domain hψ_proper ha, ?_⟩
  intro u hu
  simpa [ge_iff_le, add_comm, inner_sub_left, EReal.coe_sub] using
    optimality_add hω hω_diff hψ_proper hψ_convex hb ha hqual haω u hu

end SecondProxObjective

end
