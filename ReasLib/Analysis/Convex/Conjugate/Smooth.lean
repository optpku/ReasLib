/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.Conjugate.StrongDual
public import ReasLib.Analysis.Convex.Conjugate.InfimalConvolution
import ReasLib.Analysis.Convex.Conjugate.Proper
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Topology.Instances.EReal.Function
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Asymptotics.Lemmas
import ReasLib.Analysis.Calculus.LSmooth.UpperBound
import ReasLib.Analysis.Normed.Dual

/-!
# Smoothness and strong convexity of Fenchel conjugates

In finite dimensions, a proper lower semicontinuous function that is strongly convex
with positive modulus `σ` has an everywhere finite Fenchel conjugate on the continuous
dual, with a `1 / σ`-Lipschitz derivative. The derivative evaluates dual perturbations
at the unique maximizer of the defining pairing difference. Conversely, the conjugate
of a real convex function with a globally `1 / σ`-Lipschitz derivative is
`σ`-strongly convex on its effective domain.

The module also treats the primal conjugate on inner product spaces and uses conjugate
strong convexity to prove smoothness of a finite infimal convolution.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
-/

@[expose] public section

universe u

noncomputable section

open scoped Topology

namespace conjugate_function_strongDual

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every affine perturbation of a proper lower-semicontinuous strongly convex function has a unique maximizer. -/
private lemma existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : StrongDual ℝ E, ∃! x : E, IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x := by
  have hf_strong : is_strongly_convex_function f σ := by
    -- Express strong convexity through its extended-real predicate.
    refine is_strongly_convex_function_iff_strongConvexOn_toReal.mpr ?_
    exact ⟨hσ, hf_proper.ne_bot, hstrong⟩
  intro y
  let linearPart : E → EReal := Function.toEReal fun x : E ↦ -y x
  let φ : E → EReal := fun x ↦ linearPart x + f x
  have hlinear_ne_bot : ∀ x : E, linearPart x ≠ ⊥ := by
    -- The affine perturbation term is finite everywhere after the canonical `toEReal` lift.
    intro x
    simp [linearPart]
  have hlinear_closed : LowerSemicontinuous linearPart := by
    -- Continuity of the linear functional gives lower semicontinuity after the `toEReal` lift.
    simpa [linearPart] using!
      Function.toEReal_lowerSemicontinuous_of_continuous (-y).continuous
  have hlinear_convex : is_convex_function linearPart := by
    -- A linear functional remains convex after negation and the `toEReal` coercion.
    simpa [linearPart] using
      Function.toEReal_isConvexFunction ((-y).convexOn convex_univ)
  have hφ_closed : LowerSemicontinuous φ := by
    -- Addition preserves lower semicontinuity because the affine perturbation is finite
    -- everywhere and the strongly convex term never takes the value `⊥`.
    have hsum_closed : LowerSemicontinuous (linearPart + f) := by
      refine hlinear_closed.add' hclosed ?_
      intro x
      exact EReal.continuousAt_add
        (.inl (EReal.coe_ne_top (-y x)))
        (.inl (hlinear_ne_bot x))
    simpa [φ, Pi.add_apply] using! hsum_closed
  have hφ_strong : is_strongly_convex_function φ σ := by
    -- Adding a convex finite affine term preserves the strong-convexity modulus.
    have hsum_strong :
        is_strongly_convex_function (fun x ↦ f x + linearPart x) σ :=
      is_strongly_convex_function_add_of_is_convex_function
        hf_strong hlinear_convex hlinear_ne_bot
    simpa [φ, Pi.add_apply, add_comm] using hsum_strong
  have hφ_proper : IsProperExtendedRealFunction φ := by
    refine ⟨?_, ?_⟩
    · intro x
      simpa [φ, linearPart, Pi.add_apply] using
        (EReal.add_ne_bot_iff.mpr ⟨hlinear_ne_bot x, hf_proper.ne_bot x⟩)
    · rcases hf_proper.effective_domain_nonempty with ⟨x0, hx0⟩
      refine ⟨x0, ?_⟩
      refine mem_effective_domain.mpr ?_
      simpa [φ, linearPart, Pi.add_apply] using
        EReal.add_lt_top (EReal.coe_ne_top (-y x0)) (ne_of_lt (mem_effective_domain.mp hx0))
  have hφ_convex : is_convex_function φ := by
    refine (is_convex_function_iff_convexOn_toReal (fun z _ ↦ hφ_strong.ne_bot z)).2 ?_
    exact ((is_strongly_convex_function_iff_strongConvexOn_toReal.mp hφ_strong).2.2.strictConvexOn
      hφ_strong.sigma_pos).convexOn
  obtain ⟨x0, hx0, hg_nonempty⟩ :=
    exists_subdifferentiable_point_in_effective_domain_of_proper_convex φ hφ_proper hφ_convex
  obtain ⟨g, hg⟩ := hg_nonempty
  have hlevel :
      ∀ a : ℝ, Bornology.IsBounded {x | φ x ≤ (a : EReal)} :=
    boundedRealSublevelSets_of_stronglyConvexSubgradient hφ_strong x0 hx0 hg
  obtain ⟨xStar, hxStar, hxStarMin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets φ hφ_proper hφ_closed hlevel
  let ψ : E → EReal := fun z ↦ (y z : EReal) - f z
  have hneg_eq : (fun z ↦ -φ z) = ψ := by
    -- The affine-maximization objective is exactly the negative of the minimization objective.
    funext z
    by_cases hbot : f z = ⊥
    · simp [ψ, φ, linearPart, hbot, sub_eq_add_neg, add_comm]
    · by_cases htop : f z = ⊤
      · simp [ψ, φ, linearPart, htop, sub_eq_add_neg, add_comm]
      · lift f z to ℝ using ⟨htop, hbot⟩ with fz hfz
        dsimp [ψ, φ, linearPart]
        rw [← hfz]
        simp [sub_eq_add_neg, add_comm, EReal.neg_add]
  refine ⟨xStar, ?_, ?_⟩
  · -- Rewrite the unique minimizer of `φ` as the unique maximizer of the negated affine objective.
    have hmax_neg : IsMaxOn (fun z ↦ -φ z) Set.univ xStar :=
      hxStarMin.comp_antitone EReal.neg_strictAnti.antitone
    simpa [hneg_eq, ψ] using hmax_neg
  · intro x hx
    have hx_neg : IsMaxOn (fun z ↦ -φ z) Set.univ x := by
      simpa [hneg_eq, ψ] using hx
    have hx_min : IsMinOn φ Set.univ x :=
      by simpa only [Function.comp_def, neg_neg] using hx_neg.comp_antitone EReal.neg_strictAnti.antitone
    have hstrict :
        StrictConvexOn ℝ (effective_domain φ) (fun z ↦ (φ z).toReal) :=
      (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hφ_strong).2.2.strictConvexOn hσ
    have hx_dom : x ∈ effective_domain φ := by
      exact lt_of_le_of_lt ((isMinOn_iff.mp hx_min) xStar (Set.mem_univ _)) hxStar
    have hxStarMinReal :
        IsMinOn (fun z ↦ (φ z).toReal) (effective_domain φ) xStar := by
      rw [isMinOn_iff]
      intro z hz
      have hxStar_coe : (((φ xStar).toReal : ℝ) : EReal) = φ xStar := by
        exact
          EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar)) (hφ_proper.ne_bot xStar)
      have hz_coe : (((φ z).toReal : ℝ) : EReal) = φ z := by
        exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hφ_proper.ne_bot z)
      have hmin : φ xStar ≤ φ z := (isMinOn_iff.mp hxStarMin) z (by simp)
      rw [← hxStar_coe, ← hz_coe] at hmin
      exact_mod_cast hmin
    have hxMinReal :
        IsMinOn (fun z ↦ (φ z).toReal) (effective_domain φ) x := by
      rw [isMinOn_iff]
      intro z hz
      have hx_coe : (((φ x).toReal : ℝ) : EReal) = φ x := by
        exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx_dom)) (hφ_proper.ne_bot x)
      have hz_coe : (((φ z).toReal : ℝ) : EReal) = φ z := by
        exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hφ_proper.ne_bot z)
      have hmin : φ x ≤ φ z := (isMinOn_iff.mp hx_min) z (by simp)
      rw [← hx_coe, ← hz_coe] at hmin
      exact_mod_cast hmin
    exact
      (StrictConvexOn.eq_of_isMinOn (x := xStar) (y := x) hstrict
        hxStarMinReal hxMinReal hxStar hx_dom).symm

/-- The unique maximizer of the affine perturbation of a proper lower-semicontinuous strongly convex function. -/
private noncomputable def affineMinusMaximizer
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    StrongDual ℝ E → E :=
  fun y ↦ Classical.choose <|
    existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
      σ hσ f hf_proper hclosed hstrong y

/-- The chosen affine maximizer attains the maximum. -/
private lemma affineMinusMaximizer_isMaxOn
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ
      (affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y) := by
  -- Unpack the chosen witness from the unique-maximizer existence theorem.
  exact
    (Classical.choose_spec <|
      existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
        σ hσ f hf_proper hclosed hstrong y).1

/-- Every affine maximizer equals the chosen affine maximizer. -/
private lemma eq_affineMinusMaximizer_of_isMaxOn
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    {y : StrongDual ℝ E} {x : E}
    (hx : IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x) :
    x = affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y := by
  -- The uniqueness clause of the affine-maximizer theorem identifies all maximizers.
  exact
    (Classical.choose_spec <|
      existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
        σ hσ f hf_proper hclosed hstrong y).2 x hx

/-- The continuous linear functional defining an affine perturbation is a subgradient at its maximizer. -/
private lemma affineMinusMaximizer_mem_subdifferential
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    ((y : StrongDual ℝ E) : Module.Dual ℝ E) ∈
      ∂ f(affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y) := by
  -- Attainment yields Fenchel equality and hence subdifferential membership.
  let x := affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y
  have hmax :
      IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x := by
    simpa [x] using affineMinusMaximizer_isMaxOn σ hσ f hf_proper hclosed hstrong y
  have hconj_eq : conjugate_function f y = (y x : EReal) - f x := by
    rw [conjugate_function_apply, sSup_range]
    simpa [iSup_subtype] using IsMaxOn.iSup_eq (Set.mem_univ x) hmax
  have hpair :
      (y x : EReal) = f x + conjugate_function f y := by
    have hpair' :
        (y x : EReal) = conjugate_function f y + f x :=
      (eq_add_iff_left_eq_sub_of_ne_bot
        (a := conjugate_function f y)
        (b := f x)
        (c := (y x : EReal))
        (conjugateFunctionNeBot_ofProper f hf_proper y)
        (hf_proper.ne_bot x)
        (EReal.coe_ne_top (y x))).2 hconj_eq
    simpa [add_comm] using hpair'
  exact
    (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
      f hf_proper x y).mp hpair

/-- The affine-maximizer map is Lipschitz with constant reciprocal to the strong-convexity modulus. -/
private lemma affineMinusMaximizer_lipschitz
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y₁ y₂ : StrongDual ℝ E,
      ‖affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y₁ -
          affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y₂‖ ≤
        (1 / σ) * ‖y₁ - y₂‖ := by
  -- Strong monotonicity of `∂f` turns the two maximizer witnesses into a Lipschitz estimate.
  let T : StrongDual ℝ E → E := affineMinusMaximizer σ hσ f hf_proper hclosed hstrong
  have hquad :
      subgradient_quadratic_lower_bound f σ :=
    subgradientQuadraticLowerBound_of_strongConvexOn hσ hf_proper.ne_bot hstrong
  have hmono :
      subdifferential_strong_monotonicity f σ :=
    subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound
      hf_proper.ne_bot hquad
  intro y₁ y₂
  have hy₁ :
      ((y₁ : StrongDual ℝ E) : Module.Dual ℝ E) ∈ ∂ f(T y₁) :=
    affineMinusMaximizer_mem_subdifferential σ hσ f hf_proper hclosed hstrong y₁
  have hy₂ :
      ((y₂ : StrongDual ℝ E) : Module.Dual ℝ E) ∈ ∂ f(T y₂) :=
    affineMinusMaximizer_mem_subdifferential σ hσ f hf_proper hclosed hstrong y₂
  have hpairing :
      σ * ‖T y₁ - T y₂‖ ^ (2 : ℕ) ≤ (y₁ - y₂) (T y₁ - T y₂) := by
    simpa [T] using hmono.apply (T y₁) (T y₂) hy₁ hy₂
  have hupper :
      (y₁ - y₂) (T y₁ - T y₂) ≤ ‖y₁ - y₂‖ * ‖T y₁ - T y₂‖ :=
    (le_abs_self _).trans ((y₁ - y₂).le_opNorm (T y₁ - T y₂))
  by_cases hT : T y₁ = T y₂
  · simpa [T, hT] using (show 0 ≤ (1 / σ) * ‖y₁ - y₂‖ by positivity)
  · have hnorm_pos : 0 < ‖T y₁ - T y₂‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hT)
    have hmul :
        (σ * ‖T y₁ - T y₂‖) * ‖T y₁ - T y₂‖ ≤
          ‖y₁ - y₂‖ * ‖T y₁ - T y₂‖ := by
      calc
        (σ * ‖T y₁ - T y₂‖) * ‖T y₁ - T y₂‖ =
            σ * ‖T y₁ - T y₂‖ ^ (2 : ℕ) := by
              rw [pow_two]
              ring
        _ ≤ (y₁ - y₂) (T y₁ - T y₂) := hpairing
        _ ≤ ‖y₁ - y₂‖ * ‖T y₁ - T y₂‖ := hupper
    have hlin : σ * ‖T y₁ - T y₂‖ ≤ ‖y₁ - y₂‖ := by
      nlinarith [hmul]
    have hdiv : ‖T y₁ - T y₂‖ ≤ ‖y₁ - y₂‖ / σ := by
      exact (le_div_iff₀ hσ).2 (by simpa [mul_comm] using hlin)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

/-- The real-valued continuous-dual conjugate has derivative given by evaluation at the affine maximizer. -/
private lemma hasFDerivAt_toRealConjugate_of_affineMinusMaximizer
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    HasFDerivAt
      (fun z : StrongDual ℝ E ↦ (conjugate_function_strongDual f z).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ E
        (affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y))
      y := by
  let T : StrongDual ℝ E → E := affineMinusMaximizer σ hσ f hf_proper hclosed hstrong
  have hT_max :
      ∀ y : StrongDual ℝ E, IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ (T y) := by
    intro y'
    simpa [T] using affineMinusMaximizer_isMaxOn σ hσ f hf_proper hclosed hstrong y'
  have hT_sub :
      ∀ y : StrongDual ℝ E, ((y : StrongDual ℝ E) : Module.Dual ℝ E) ∈ ∂ f(T y) := by
    intro y'
    simpa [T] using affineMinusMaximizer_mem_subdifferential σ hσ f hf_proper hclosed hstrong y'
  have hT_lip :
      ∀ y₁ y₂ : StrongDual ℝ E,
        ‖T y₁ - T y₂‖ ≤ (1 / σ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    simpa [T] using affineMinusMaximizer_lipschitz σ hσ f hf_proper hclosed hstrong y₁ y₂
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let L : StrongDual ℝ E →L[ℝ] ℝ := NormedSpace.inclusionInDoubleDual ℝ E (T y)
  have hT_eff :
      ∀ z : StrongDual ℝ E, T z ∈ effective_domain f := by
    intro z
    exact (mem_subdifferential.mp (hT_sub z)).1
  have hconj_eq :
      ∀ z : StrongDual ℝ E,
        conjugate_function_strongDual f z = (z (T z) : EReal) - f (T z) := by
    intro z
    rw [conjugate_function_strongDual_apply, conjugate_function_apply, sSup_range]
    simpa [iSup_subtype] using IsMaxOn.iSup_eq (Set.mem_univ (T z)) (hT_max z)
  have hconj_coe :
      ∀ z : StrongDual ℝ E,
        conjugate_function_strongDual f z =
          (((conjugate_function_strongDual f z).toReal : ℝ) : EReal) := by
    intro z
    have hfz :
        f (T z) = (((f (T z)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp (hT_eff z)))
        (hf_proper.ne_bot (T z))).symm
    have htop : conjugate_function_strongDual f z ≠ ⊤ := by
      rw [hconj_eq z, hfz, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    exact (EReal.coe_toReal htop (conjugateFunctionNeBot_ofProper f hf_proper z)).symm
  have hconj_toReal :
      ∀ z : StrongDual ℝ E,
        (conjugate_function_strongDual f z).toReal = z (T z) - (f (T z)).toReal := by
    intro z
    rw [hconj_eq z]
    simpa using
      (EReal.toReal_sub
        (EReal.coe_ne_top _)
        (EReal.coe_ne_bot _)
        (ne_of_lt (mem_effective_domain.mp (hT_eff z)))
        (hf_proper.ne_bot (T z)))
  have hbig :
      (fun h : StrongDual ℝ E ↦
        (conjugate_function_strongDual f (y + h)).toReal -
          (conjugate_function_strongDual f y).toReal - L h) =O[𝓝 0]
        (fun h : StrongDual ℝ E ↦ ‖h‖ ^ (2 : ℕ)) := by
    refine Asymptotics.IsBigO.of_bound (1 / σ) (Filter.Eventually.of_forall ?_)
    intro h
    have hy_eq :
        conjugate_function_strongDual f y =
          (y (T y) : EReal) - f (T y) := by
      exact hconj_eq y
    have hy_real :
        (conjugate_function_strongDual f y).toReal = y (T y) - (f (T y)).toReal := by
      exact hconj_toReal y
    have hyh_term :
        ((y + h) (T y) : EReal) - f (T y) ≤
          conjugate_function_strongDual f (y + h) := by
      rw [conjugate_function_strongDual_apply, conjugate_function_apply]
      exact le_sSup (Set.mem_range_self (T y))
    have hnonneg :
        0 ≤
          (conjugate_function_strongDual f (y + h)).toReal -
            (conjugate_function_strongDual f y).toReal - L h := by
      have hyh_real :
          (y + h) (T y) - (f (T y)).toReal ≤
            (conjugate_function_strongDual f (y + h)).toReal := by
        have hfy :
            f (T y) = (((f (T y)).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp (hT_eff y)))
            (hf_proper.ne_bot (T y))).symm
        have hyh_term' := hyh_term
        rw [hfy, hconj_coe (y + h), ← EReal.coe_sub] at hyh_term'
        exact EReal.coe_le_coe_iff.mp hyh_term'
      have hL_apply : L h = h (T y) := by
        rfl
      have hyh_apply : (y + h) (T y) = y (T y) + h (T y) := by
        simp
      have hyh_real' :
          y (T y) + h (T y) - (f (T y)).toReal ≤
            (conjugate_function_strongDual f (y + h)).toReal := by
        simpa [hyh_apply] using hyh_real
      rw [hy_real, hL_apply]
      linarith
    have hyh_eq :
        conjugate_function_strongDual f (y + h) =
          (((y + h) (T (y + h)) : ℝ) : EReal) - f (T (y + h)) := by
      exact hconj_eq (y + h)
    have hy_term :
        (y (T (y + h)) : EReal) - f (T (y + h)) ≤
          conjugate_function_strongDual f y := by
      rw [conjugate_function_strongDual_apply, conjugate_function_apply]
      exact le_sSup (Set.mem_range_self (T (y + h)))
    have hy_upper :
        (conjugate_function_strongDual f (y + h)).toReal -
            (conjugate_function_strongDual f y).toReal - L h ≤
          h (T (y + h) - T y) := by
      have hyh_real :
          (conjugate_function_strongDual f (y + h)).toReal =
            (y + h) (T (y + h)) - (f (T (y + h))).toReal := by
        exact hconj_toReal (y + h)
      have hy_real' :
          y (T (y + h)) - (f (T (y + h))).toReal ≤
            (conjugate_function_strongDual f y).toReal := by
        have hfyh :
            f (T (y + h)) = (((f (T (y + h))).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp (hT_eff (y + h))))
            (hf_proper.ne_bot (T (y + h)))).symm
        have hy_term' := hy_term
        rw [hfyh, hconj_coe y, ← EReal.coe_sub] at hy_term'
        exact EReal.coe_le_coe_iff.mp hy_term'
      have hL_apply : L h = h (T y) := by
        rfl
      have hyh_apply :
          (y + h) (T (y + h)) = y (T (y + h)) + h (T (y + h)) := by
        simp
      have hyh_upper' :
          (conjugate_function_strongDual f (y + h)).toReal ≤
            (conjugate_function_strongDual f y).toReal + h (T (y + h)) := by
        rw [hyh_real, hyh_apply]
        linarith
      have hh_eval :
          h (T (y + h) - T y) = h (T (y + h)) - h (T y) := by
        simp
      rw [hL_apply, hh_eval]
      linarith
    have hquad :
        (conjugate_function_strongDual f (y + h)).toReal -
            (conjugate_function_strongDual f y).toReal - L h ≤
          (1 / σ) * ‖h‖ ^ (2 : ℕ) := by
      have hstep :
          (conjugate_function_strongDual f (y + h)).toReal -
              (conjugate_function_strongDual f y).toReal - L h ≤
            ‖h‖ * ‖T (y + h) - T y‖ := by
        exact le_trans hy_upper <|
          le_trans (le_abs_self _) (h.le_opNorm (T (y + h) - T y))
      have hlip :
          ‖h‖ * ‖T (y + h) - T y‖ ≤
            ‖h‖ * ((1 / σ) * ‖(y + h) - y‖) := by
        exact mul_le_mul_of_nonneg_left (hT_lip (y + h) y) (norm_nonneg h)
      have hnorm :
          ‖h‖ * ((1 / σ) * ‖(y + h) - y‖) = (1 / σ) * ‖h‖ ^ (2 : ℕ) := by
        simp [pow_two, mul_left_comm]
      exact (le_trans hstep hlip).trans_eq hnorm
    have habs :
        ‖(conjugate_function_strongDual f (y + h)).toReal -
            (conjugate_function_strongDual f y).toReal - L h‖ ≤
          (1 / σ) * ‖‖h‖ ^ (2 : ℕ)‖ := by
      have hpow_nonneg : 0 ≤ ‖h‖ ^ (2 : ℕ) := by
        positivity
      have hnorm_eq :
          ‖(conjugate_function_strongDual f (y + h)).toReal -
              (conjugate_function_strongDual f y).toReal - L h‖ =
            (conjugate_function_strongDual f (y + h)).toReal -
              (conjugate_function_strongDual f y).toReal - L h := by
        simpa using (Real.norm_of_nonneg hnonneg)
      rw [hnorm_eq]
      simpa [Real.norm_of_nonneg hpow_nonneg] using hquad
    exact habs
  have hsmallPow :
      (fun h : StrongDual ℝ E ↦ ‖h‖ ^ (2 : ℕ)) =o[𝓝 0] fun h ↦ h := by
    simpa using
      (Asymptotics.isLittleO_norm_pow_id (E' := StrongDual ℝ E) (n := 2) (by norm_num))
  simpa [L] using (hbig.trans_isLittleO hsmallPow)

/-- The real-valued continuous-dual conjugate of a proper lower-semicontinuous strongly convex function is globally smooth with reciprocal modulus. -/
theorem isLSmoothOn_of_strongConvexOn
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f y).toReal)
      Set.univ
      (Real.toNNReal (1 / σ)) := by
  let T : StrongDual ℝ E → E := affineMinusMaximizer σ hσ f hf_proper hclosed hstrong
  have hT_lip :
      ∀ y₁ y₂ : StrongDual ℝ E,
        ‖T y₁ - T y₂‖ ≤ (1 / σ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    simpa [T] using affineMinusMaximizer_lipschitz σ hσ f hf_proper hclosed hstrong y₁ y₂
  rw [is_l_smooth_on_iff]
  refine ⟨?_, ?_⟩
  · intro y _hy
    exact
      (hasFDerivAt_toRealConjugate_of_affineMinusMaximizer
        σ hσ f hf_proper hclosed hstrong y).differentiableAt
  · intro y _hy z _hz
    have hyz :
        fderiv ℝ (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f y).toReal) y =
          NormedSpace.inclusionInDoubleDual ℝ E (T y) := by
      simpa [T] using
        (hasFDerivAt_toRealConjugate_of_affineMinusMaximizer
          σ hσ f hf_proper hclosed hstrong y).fderiv
    have hzz :
        fderiv ℝ (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f y).toReal) z =
          NormedSpace.inclusionInDoubleDual ℝ E (T z) := by
      simpa [T] using
        (hasFDerivAt_toRealConjugate_of_affineMinusMaximizer
          σ hσ f hf_proper hclosed hstrong z).fderiv
    rw [hyz, hzz]
    calc
      ‖NormedSpace.inclusionInDoubleDual ℝ E (T y) -
          NormedSpace.inclusionInDoubleDual ℝ E (T z)‖
          = ‖NormedSpace.inclusionInDoubleDual ℝ E (T y - T z)‖ := by
              simp
      _ = ‖T y - T z‖ := by
            exact
              (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (T y - T z)
      _ ≤ (1 / σ) * ‖y - z‖ := hT_lip y z
      _ = ((Real.toNNReal (1 / σ) : NNReal) : ℝ) * ‖y - z‖ := by
            have hσinv_nonneg : 0 ≤ 1 / σ := by
              positivity
            have hσnn : ((Real.toNNReal (1 / σ) : NNReal) : ℝ) = 1 / σ := by
              simpa using
                congrArg (fun r : NNReal => (r : ℝ)) (Real.toNNReal_of_nonneg hσinv_nonneg)
            rw [hσnn]

/-- If `a + b = 1`, then the weighted sum
`a * A² + b * B²` dominates `a * b * (A + B)²`. -/
private lemma weightedSqNorm_lowerBound
    {a b A B : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b = 1) :
    a * A ^ (2 : ℕ) + b * B ^ (2 : ℕ) ≥ a * b * (A + B) ^ (2 : ℕ) := by
  -- The scalar identity `(a * A - b * B)^2 ≥ 0` is exactly the needed weighted estimate.
  have hb_eq : b = 1 - a := by
    linarith
  rw [hb_eq]
  nlinarith [sq_nonneg (a * A - (1 - a) * B)]

/-- Global `(1 / σ)`-smoothness of `f` gives a quadratic lower support
estimate for its continuous-dual Fenchel conjugate at every primal basepoint. -/
private lemma conjugateStrongDual_lowerBound_of_smoothBasepoint
    (σ : ℝ) (hσ : 0 < σ) {f : E → ℝ}
    (hf_smooth : is_l_smooth_on f Set.univ (Real.toNNReal (1 / σ)))
    (x : E) (y : StrongDual ℝ E) :
    conjugate_function_strongDual f.toEReal y ≥
      (y x : EReal) - f x +
        ((((σ / 2) * ‖y - fderiv ℝ f x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
  let v : StrongDual ℝ E := y - fderiv ℝ f x
  by_cases hv : v = 0
  · -- When the dual mismatch vanishes, evaluating the conjugate at `x` already gives the claim.
    rw [conjugate_function_strongDual_apply, conjugate_function_apply]
    simpa [v, hv] using
      (le_sSup (Set.mem_range_self x) :
        (y x : EReal) - f x ≤
          sSup (Set.range fun z : E ↦ (y z : EReal) - f z))
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hv_dual_pos :
        0 < dualNorm ((v : StrongDual ℝ E) : Module.Dual ℝ E) := by
      simpa [dualNorm_coeStrongDual_eq_norm] using hv_pos
    obtain ⟨u, hu_norm, hu_dual⟩ :=
      exists_unitDualNormWitnessOfPos
        (((v : StrongDual ℝ E) : Module.Dual ℝ E))
        hv_dual_pos
    let z : E := x + (σ * ‖v‖) • u
    have hz_sub : z - x = (σ * ‖v‖) • u := by
      simp [z]
    have hs_nonneg : 0 ≤ σ * ‖v‖ := mul_nonneg hσ.le (norm_nonneg _)
    have hnorm_shift : ‖z - x‖ = σ * ‖v‖ := by
      rw [hz_sub, norm_smul, hu_norm, Real.norm_of_nonneg hs_nonneg, mul_one]
    have hdescent :=
      is_l_smooth_on_univ_fderiv_descent hf_smooth x z
    have hdescent' :
        f z ≤
          f x + fderiv ℝ f x ((σ * ‖v‖) • u) +
            (((1 / σ) / 2) * (σ * ‖v‖) ^ (2 : ℕ)) := by
      have hσinv_nonneg : 0 ≤ 1 / σ := by
        positivity
      rw [hz_sub, Real.toNNReal_of_nonneg hσinv_nonneg] at hdescent
      have hnorm_step : ‖(σ * ‖v‖) • u‖ = σ * ‖v‖ := by
        rw [norm_smul, hu_norm, Real.norm_of_nonneg hs_nonneg, mul_one]
      rw [hnorm_step] at hdescent
      simpa using hdescent
    have hvu : v u = ‖v‖ := by
      simpa [dualNorm_coeStrongDual_eq_norm] using hu_dual
    have hv_eval :
        v ((σ * ‖v‖) • u) = σ * ‖v‖ ^ (2 : ℕ) := by
      rw [map_smul, smul_eq_mul, hvu]
      ring
    have hv_expand :
        y ((σ * ‖v‖) • u) - fderiv ℝ f x ((σ * ‖v‖) • u) =
          σ * ‖v‖ ^ (2 : ℕ) := by
      change v ((σ * ‖v‖) • u) = σ * ‖v‖ ^ (2 : ℕ)
      simpa [v, LinearMap.sub_apply] using hv_eval
    have hquad :
        (((1 / σ) / 2) * (σ * ‖v‖) ^ (2 : ℕ)) = (σ / 2) * ‖v‖ ^ (2 : ℕ) := by
      field_simp [hσ.ne']
    have hreal :
        y z - f z ≥ y x - f x + (σ / 2) * ‖v‖ ^ (2 : ℕ) := by
      -- Evaluate the smooth upper model at the norm-attaining step and collect the exact gain.
      rw [show y z = y x + y ((σ * ‖v‖) • u) by simp [z]]
      nlinarith [hdescent', hv_expand, hquad]
    have hz_eval :
        ((y z : EReal) - f z) ≤ conjugate_function_strongDual f.toEReal y := by
      rw [conjugate_function_strongDual_apply, conjugate_function_apply]
      exact le_sSup (Set.mem_range_self z)
    have hreal_ereal :
        ((((y x - f x + (σ / 2) * ‖v‖ ^ (2 : ℕ) : ℝ)) : EReal)) ≤
          ((y z : EReal) - f z) := by
      exact EReal.coe_le_coe hreal
    exact
      le_trans
        (by
          simpa [v, EReal.coe_add, add_assoc, add_left_comm, add_comm, EReal.coe_sub] using
            hreal_ereal)
        hz_eval

omit [FiniteDimensional ℝ E] in
/-- Every finite conjugate value admits an
`ε`-Fenchel witness from the supremum definition. -/
private lemma approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual
    {f : E → ℝ} {y : StrongDual ℝ E} {ε : ℝ}
    (hy : y ∈ effective_domain (conjugate_function_strongDual f.toEReal))
    (hε : 0 < ε) :
    ∃ x : E,
      conjugate_function_strongDual f.toEReal y - (ε : EReal) <
        (y x : EReal) - f x := by
  let gy : EReal := conjugate_function_strongDual f.toEReal y
  let s : Set EReal := Set.range fun x : E ↦ (y x : EReal) - f x
  have hf_proper : IsProperExtendedRealFunction f.toEReal := Function.toEReal_isProper f
  have hgy_ne_bot : gy ≠ ⊥ := by
    simpa [gy, conjugate_function_strongDual_apply] using
      conjugate_function_ne_bot_of_proper f.toEReal hf_proper y.toLinearMap
  have hgy_eq : gy = ((((gy.toReal : ℝ)) : EReal)) := by
    exact (EReal.coe_toReal (ne_of_lt hy) hgy_ne_bot).symm
  have hlt :
      gy - (ε : EReal) < sSup s := by
    have hlt_real : gy.toReal - ε < gy.toReal := by
      linarith
    have hlt_coe : (((gy.toReal - ε : ℝ)) : EReal) < gy := by
      rw [hgy_eq]
      exact_mod_cast hlt_real
    have hgy_sup : gy = sSup s := by
      change conjugate_function_strongDual f.toEReal y = sSup s
      rw [conjugate_function_strongDual_apply, conjugate_function_apply]
      apply congrArg sSup
      ext a
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        simp [Function.toEReal]
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        simp [Function.toEReal]
    have hlt_gy : gy - (ε : EReal) < gy := by
      rw [hgy_eq, ← EReal.coe_sub]
      have hlt_coe' := hlt_coe
      rw [hgy_eq] at hlt_coe'
      exact hlt_coe'
    exact hgy_sup ▸ hlt_gy
  obtain ⟨a, ha, hlt'⟩ := lt_sSup_iff.mp hlt
  rcases ha with ⟨x, rfl⟩
  refine ⟨x, ?_⟩
  change gy - (ε : EReal) < (y x : EReal) - f x
  exact hlt'

end conjugate_function_strongDual

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `f : E → ℝ` is convex and `(1 / σ)`-smooth on
`Set.univ`, then its Fenchel conjugate on `StrongDual ℝ E` is `σ`-strongly convex on its effective domain. -/
theorem strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth
    (σ : ℝ) (hσ : 0 < σ) (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (Real.toNNReal (1 / σ))) :
    StrongConvexOn
      (effective_domain (conjugate_function_strongDual f.toEReal))
      σ
      (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f.toEReal y).toReal) := by
  let _ := hf_convex
  let g : StrongDual ℝ E → EReal := conjugate_function_strongDual f.toEReal
  have hf_proper : IsProperExtendedRealFunction f.toEReal := Function.toEReal_isProper f
  have hg_convex : is_convex_function g :=
    (conjugateFunctionStrongDual_closedConvex f.toEReal).2
  refine ⟨?_, ?_⟩
  · -- The conjugate effective domain is convex because the continuous-dual conjugate is convex.
    simpa [g] using effective_domain_convex_of_is_convex_function hg_convex
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    let y : StrongDual ℝ E := a • y₁ + b • y₂
    have hy : y ∈ effective_domain g := by
      simpa [g, y] using
        (effective_domain_convex_of_is_convex_function hg_convex) hy₁ hy₂ ha hb hab
    have hg_ne_bot : ∀ z : StrongDual ℝ E, g z ≠ ⊥ := by
      intro z
      simpa [g, conjugate_function_strongDual_apply] using
        conjugate_function_ne_bot_of_proper f.toEReal hf_proper z.toLinearMap
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x, hxε⟩ :=
      conjugate_function_strongDual.approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual
        (f := f) hy hε
    let u : StrongDual ℝ E := fderiv ℝ f x
    let q₁ : ℝ := (σ / 2) * ‖y₁ - u‖ ^ (2 : ℕ)
    let q₂ : ℝ := (σ / 2) * ‖y₂ - u‖ ^ (2 : ℕ)
    have hy₁_eq : conjugate_function_strongDual f.toEReal y₁ = ((((g y₁).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hy₁) (hg_ne_bot y₁)).symm
    have hy₂_eq : conjugate_function_strongDual f.toEReal y₂ = ((((g y₂).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hy₂) (hg_ne_bot y₂)).symm
    have hy_eq : conjugate_function_strongDual f.toEReal y = ((((g y).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hy) (hg_ne_bot y)).symm
    have h₁ :
        y₁ x - f x + q₁ ≤ (g y₁).toReal := by
      -- Apply the smooth basepoint lower-support estimate at `x` and convert the finite
      -- `EReal` inequality back to `ℝ`.
      have hlower :=
        conjugate_function_strongDual.conjugateStrongDual_lowerBound_of_smoothBasepoint
          (σ := σ) hσ hf_smooth x y₁
      rw [ge_iff_le, hy₁_eq] at hlower
      exact_mod_cast hlower
    have h₂ :
        y₂ x - f x + q₂ ≤ (g y₂).toReal := by
      -- The same lower-support estimate controls the second endpoint at the same primal point.
      have hlower :=
        conjugate_function_strongDual.conjugateStrongDual_lowerBound_of_smoothBasepoint
          (σ := σ) hσ hf_smooth x y₂
      rw [ge_iff_le, hy₂_eq] at hlower
      exact_mod_cast hlower
    have hxε_real :
        (g y).toReal - ε < y x - f x := by
      -- Unpack the `ε`-Fenchel witness from the conjugate supremum definition.
      rw [hy_eq] at hxε
      exact_mod_cast hxε
    have hweighted :
        y x - f x + (a * q₁ + b * q₂) ≤
          a * (g y₁).toReal + b * (g y₂).toReal := by
      have hmul :
          a * (y₁ x - f x + q₁) + b * (y₂ x - f x + q₂) ≤
            a * (g y₁).toReal + b * (g y₂).toReal := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left h₁ ha)
          (mul_le_mul_of_nonneg_left h₂ hb)
      have hrewrite :
          a * (y₁ x - f x + q₁) + b * (y₂ x - f x + q₂) =
            y x - f x + (a * q₁ + b * q₂) := by
        rw [show y x = a * y₁ x + b * y₂ x by simp [y]]
        have hfx : a * f x + b * f x = f x := by
          calc
            a * f x + b * f x = (a + b) * f x := by ring
            _ = f x := by rw [hab, one_mul]
        nlinarith [hfx]
      rwa [hrewrite] at hmul
    have htri :
        ‖y₁ - y₂‖ ≤ ‖y₁ - u‖ + ‖y₂ - u‖ := by
      -- Compare the endpoint gap to the sum of the two deviations from the same base dual point.
      have hrewrite : y₁ - y₂ = (y₁ - u) - (y₂ - u) := by
        abel
      rw [hrewrite]
      exact norm_sub_le _ _
    have hquadratic :
        (σ / 2) * a * b * ‖y₁ - y₂‖ ^ (2 : ℕ) ≤ a * q₁ + b * q₂ := by
      -- Triangle inequality plus the scalar weighted-square estimate yields the Banach-space
      -- lower bound needed for the strong-convexity gap.
      have hsq_gap :
          ‖y₁ - y₂‖ ^ (2 : ℕ) ≤ (‖y₁ - u‖ + ‖y₂ - u‖) ^ (2 : ℕ) := by
        have hsum_nonneg : 0 ≤ ‖y₁ - u‖ + ‖y₂ - u‖ := by
          positivity
        nlinarith [htri, hsum_nonneg, norm_nonneg (y₁ - y₂)]
      have hsq_weighted :
          a * ‖y₁ - u‖ ^ (2 : ℕ) + b * ‖y₂ - u‖ ^ (2 : ℕ) ≥
            a * b * (‖y₁ - u‖ + ‖y₂ - u‖) ^ (2 : ℕ) :=
        conjugate_function_strongDual.weightedSqNorm_lowerBound ha hb hab
      have hmid :
          a * b * ‖y₁ - y₂‖ ^ (2 : ℕ) ≤
            a * ‖y₁ - u‖ ^ (2 : ℕ) + b * ‖y₂ - u‖ ^ (2 : ℕ) := by
        have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
        have hgap_scaled :
            a * b * ‖y₁ - y₂‖ ^ (2 : ℕ) ≤
              a * b * (‖y₁ - u‖ + ‖y₂ - u‖) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hsq_gap hab_nonneg
        exact le_trans hgap_scaled hsq_weighted
      have hscale :
          (σ / 2) * (a * b * ‖y₁ - y₂‖ ^ (2 : ℕ)) ≤
            (σ / 2) * (a * ‖y₁ - u‖ ^ (2 : ℕ) + b * ‖y₂ - u‖ ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hmid (by positivity)
      simpa [q₁, q₂, mul_add, add_comm, add_left_comm, add_assoc, mul_assoc, mul_left_comm,
        mul_comm] using hscale
    -- Combine the witness inequality with the two endpoint lower-support estimates and the
    -- quadratic deviation bound, then let `ε → 0`.
    have hfinal :
        (g y).toReal ≤
          a * (g y₁).toReal + b * (g y₂).toReal -
            (σ / 2) * a * b * ‖y₁ - y₂‖ ^ (2 : ℕ) + ε := by
      linarith [hxε_real, hweighted, hquadratic]
    simpa [g, y, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm,
      add_comm] using hfinal

/-- If `f : E → EReal` is proper, closed, and `σ`-strongly convex, then its Fenchel conjugate on
`StrongDual ℝ E` is finite everywhere. -/
theorem conjugate_function_finite_of_proper_closed_strongConvexOn
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : StrongDual ℝ E,
      conjugate_function_strongDual f y ≠ ⊥ ∧ conjugate_function_strongDual f y < ⊤ := by
  -- Route correction: minimize the affine perturbation `x ↦ (- y x : EReal) + f x`, then turn
  -- the minimizer inequality into a pointwise upper bound on the conjugate supremum.
  have hf_strong : is_strongly_convex_function f σ := by
    refine is_strongly_convex_function_iff_strongConvexOn_toReal.mpr ?_
    exact ⟨hσ, hf_proper.ne_bot, hstrong⟩
  intro y
  let linearPart : E → EReal := Function.toEReal fun x : E ↦ -y x
  let φ : E → EReal := fun x ↦ linearPart x + f x
  have hlinear_ne_bot : ∀ x : E, linearPart x ≠ ⊥ := by
    intro x
    simp [linearPart]
  have hlinear_closed : LowerSemicontinuous linearPart := by
    -- The affine perturbation term is continuous after the canonical `toEReal` lift.
    simpa [linearPart] using!
      Function.toEReal_lowerSemicontinuous_of_continuous (-y).continuous
  have hlinear_convex : is_convex_function linearPart := by
    -- A linear functional remains convex after negation and the `toEReal` lift.
    simpa [linearPart] using
      Function.toEReal_isConvexFunction ((-y).convexOn convex_univ)
  have hφ_closed : LowerSemicontinuous φ := by
    -- Addition is continuous because the linear perturbation is finite everywhere and `f` never
    -- takes the value `⊥`.
    have hsum_closed : LowerSemicontinuous (linearPart + f) := by
      refine hlinear_closed.add' hclosed ?_
      intro x
      exact EReal.continuousAt_add
        (.inl (EReal.coe_ne_top (-y x)))
        (.inl (hlinear_ne_bot x))
    simpa [φ, Pi.add_apply] using! hsum_closed
  have hφ_strong : is_strongly_convex_function φ σ := by
    -- Adding a convex finite affine term preserves the strong-convexity modulus.
    have hsum_strong :
        is_strongly_convex_function (fun x ↦ f x + linearPart x) σ :=
      is_strongly_convex_function_add_of_is_convex_function
        hf_strong hlinear_convex hlinear_ne_bot
    simpa [φ, Pi.add_apply, add_comm] using hsum_strong
  have hφ_proper : IsProperExtendedRealFunction φ := by
    refine ⟨?_, ?_⟩
    · intro x
      simpa [φ, linearPart, Pi.add_apply] using
        (EReal.add_ne_bot_iff.mpr ⟨hlinear_ne_bot x, hf_proper.ne_bot x⟩)
    · rcases hf_proper.effective_domain_nonempty with ⟨x0, hx0⟩
      refine ⟨x0, ?_⟩
      refine mem_effective_domain.mpr ?_
      simpa [φ, linearPart, Pi.add_apply] using
        EReal.add_lt_top (EReal.coe_ne_top (-y x0)) (ne_of_lt (mem_effective_domain.mp hx0))
  have hφ_convex : is_convex_function φ := by
    refine (is_convex_function_iff_convexOn_toReal (fun z _ ↦ hφ_strong.ne_bot z)).2 ?_
    exact ((is_strongly_convex_function_iff_strongConvexOn_toReal.mp hφ_strong).2.2.strictConvexOn
      hφ_strong.sigma_pos).convexOn
  obtain ⟨x0, hx0, hg_nonempty⟩ :=
    exists_subdifferentiable_point_in_effective_domain_of_proper_convex φ hφ_proper hφ_convex
  obtain ⟨g, hg⟩ := hg_nonempty
  have hlevel :
      ∀ a : ℝ, Bornology.IsBounded {x | φ x ≤ (a : EReal)} :=
    boundedRealSublevelSets_of_stronglyConvexSubgradient hφ_strong x0 hx0 hg
  obtain ⟨xStar, hxStar, hxStarMin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets φ hφ_proper hφ_closed hlevel
  have hphi_domain_eq :
      effective_domain φ = effective_domain f := by
    ext x
    constructor
    · intro hx
      rw [mem_effective_domain] at hx ⊢
      by_contra hfx
      have hfx_top : f x = ⊤ := le_antisymm le_top (not_lt.mp hfx)
      have hphi_top : φ x = ⊤ := by
        simp [φ, linearPart, hfx_top]
      exact hx.ne hphi_top
    · intro hx
      refine mem_effective_domain.mpr ?_
      rw [mem_effective_domain] at hx
      simpa [φ, linearPart] using
        EReal.add_lt_top (EReal.coe_ne_top (-y x)) (ne_of_lt hx)
  have hxStar_f : xStar ∈ effective_domain f := by
    simpa [hphi_domain_eq] using hxStar
  have hxStar_f_eq : f xStar = (((f xStar).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar_f))
        (hf_proper.ne_bot xStar)).symm
  have hbound :
      conjugate_function_strongDual f y ≤ (y xStar : EReal) - f xStar := by
    rw [conjugate_function_strongDual_apply, conjugate_function_apply]
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ effective_domain f
    · have hφx : x ∈ effective_domain φ := by
        simpa [hphi_domain_eq] using hx
      have hmin : φ xStar ≤ φ x := (isMinOn_iff.mp hxStarMin) x (by simp)
      have hφxStar_eq : φ xStar = (((φ xStar).toReal : ℝ) : EReal) := by
        exact
          (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar))
            (hφ_proper.ne_bot xStar)).symm
      have hφx_eq : φ x = (((φ x).toReal : ℝ) : EReal) := by
        exact
          (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hφx))
            (hφ_proper.ne_bot x)).symm
      have hreal : (φ xStar).toReal ≤ (φ x).toReal := by
        rw [hφxStar_eq, hφx_eq] at hmin
        exact_mod_cast hmin
      have hφxStar_toReal : (φ xStar).toReal = (f xStar).toReal - y xStar := by
        -- Expand the finite affine perturbation into a real-valued expression.
        simpa [φ, linearPart, Pi.add_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using
            (EReal.toReal_add (EReal.coe_ne_top (-y xStar)) (EReal.coe_ne_bot (-y xStar))
              (ne_of_lt (mem_effective_domain.mp hxStar_f)) (hf_proper.ne_bot xStar))
      have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) := by
        exact
          (EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx))
            (hf_proper.ne_bot x)).symm
      have hφx_toReal : (φ x).toReal = (f x).toReal - y x := by
        -- The same finite-value normalization applies at any effective-domain point of `f`.
        simpa [φ, linearPart, Pi.add_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using
            (EReal.toReal_add (EReal.coe_ne_top (-y x)) (EReal.coe_ne_bot (-y x))
              (ne_of_lt (mem_effective_domain.mp hx)) (hf_proper.ne_bot x))
      have hpair_real : y x - (f x).toReal ≤ y xStar - (f xStar).toReal := by
        rw [hφxStar_toReal, hφx_toReal] at hreal
        linarith
      have hpair_ereal :
          (((y x - (f x).toReal : ℝ) : EReal)) ≤
            (((y xStar - (f xStar).toReal : ℝ) : EReal)) :=
        EReal.coe_le_coe hpair_real
      have hpair_ereal' : (y x : EReal) - f x ≤ (y xStar : EReal) - f xStar := by
        rw [hxStar_f_eq, hfx_eq]
        rw [← EReal.coe_sub, ← EReal.coe_sub]
        exact hpair_ereal
      simpa using hpair_ereal'
    · have hxtop : f x = ⊤ := by
        exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hx))
      simp [hxtop]
  have htop : conjugate_function_strongDual f y < ⊤ := by
    have hfinite_rhs : (y xStar : EReal) - f xStar < ⊤ := by
      rw [hxStar_f_eq]
      simpa [EReal.coe_sub] using EReal.coe_lt_top (y xStar - (f xStar).toReal)
    exact lt_of_le_of_lt hbound hfinite_rhs
  refine ⟨?_, htop⟩
  exact conjugateFunctionNeBot_ofProper f hf_proper y

/-- The algebraic Fenchel conjugate of a proper lower semicontinuous function with
positive strong convexity modulus `σ` on its effective domain is finite at every dual point. -/
lemma conjugate_function.finite_of_strongConvexOn
    {σ : ℝ} {f : E → EReal}
    (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : Module.Dual ℝ E, conjugate_function f y ≠ ⊥ ∧ conjugate_function f y < ⊤ := by
  intro y
  simpa only [conjugate_function_strongDual_apply, LinearMap.coe_toContinuousLinearMap] using
    conjugate_function_finite_of_proper_closed_strongConvexOn
      σ hσ f hf_proper hf_closed hstrong (LinearMap.toContinuousLinearMap y)

end

namespace conjugate_function_primal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The real-valued primal conjugate of a proper lower-semicontinuous strongly convex function
is globally smooth with reciprocal modulus. -/
theorem isLSmoothOn_of_strongConvexOn
    (σ : Set.Ioi (0 : ℝ)) (f : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun x : E ↦ (conjugate_function_primal f x).toReal)
      Set.univ
      (Real.toNNReal (1 / (σ : ℝ))) := by
  exact (conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn
    (σ : ℝ) σ.2 f hf_proper hclosed hstrong).comp_linearIsometry
      (InnerProductSpace.toDualMap ℝ E)
      (fun y ↦ (conjugate_function_strongDual f y).toReal)
      (Real.toNNReal (1 / (σ : ℝ)))

/-- The real part of the primal conjugate of a proper lower semicontinuous function
with positive strong convexity modulus `σ` on its effective domain is differentiable at
every point `g`. -/
theorem differentiableAt_of_proper_closed_strongConvexOn
    {σ : ℝ} {f : E → EReal}
    (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (g : E) :
    DifferentiableAt ℝ (fun y : E ↦ (conjugate_function_primal f y).toReal) g := by
  exact (isLSmoothOn_of_strongConvexOn ⟨σ, hσ⟩ f hf_proper hf_closed hstrong).1 g (by simp)

end conjugate_function_primal

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of the continuous-dual conjugates of two proper convex functions is proper
when their infimal convolution is everywhere finite. -/
private lemma sumConjugatesStrongDual_isProper
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    IsProperExtendedRealFunction
      (fun y : StrongDual ℝ E ↦
        conjugate_function_strongDual f y + conjugate_function_strongDual ω y) := by
  have hconv : is_convex_function (f □ ω) :=
    infimal_convolution.isConvex_of_ne_bot
      f ω hf_convex hω_convex hf_proper.ne_bot hω_proper.ne_bot
  have hproper : IsProperExtendedRealFunction (f □ ω) := by
    rw [Function.eq_toEReal_toReal_of_realValued (f □ ω) h_infimal_real]
    exact Function.toEReal_isProper _
  have hconj := isProperExtendedRealFunction_conjugate_function (f □ ω) hproper hconv
  have hsum (y : StrongDual ℝ E) :
      conjugate_function_strongDual f y + conjugate_function_strongDual ω y =
        conjugate_function (f □ ω) y := by
    exact (congrFun
      (conjugate_function_infimal_convolution_eq_add_of_proper f ω hf_proper hω_proper) y).symm
  refine ⟨fun y ↦ (hsum y).symm ▸ hconj.ne_bot y, ?_⟩
  rcases hconj.effective_domain_nonempty with ⟨y, hy⟩
  refine ⟨LinearMap.toContinuousLinearMap y, mem_effective_domain.mpr ?_⟩
  rw [hsum]
  simpa using mem_effective_domain.mp hy

omit [FiniteDimensional ℝ E] in
/-- Adding the convex conjugate of `f` preserves the strong convexity modulus of the
continuous-dual conjugate of `ω` on the effective domain of the sum. -/
private lemma sumConjugatesStrongDual_strongConvexOn
    (f ω : E → EReal) (L : NNReal) (hL_pos : 0 < L) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_convex : is_convex_function f)
    (hω_star_strong :
      StrongConvexOn
        (effective_domain (conjugate_function_strongDual ω))
        (1 / (L : ℝ))
        (fun y ↦ (conjugate_function_strongDual ω y).toReal)) :
    StrongConvexOn
      (effective_domain
        (fun y : StrongDual ℝ E ↦
          conjugate_function_strongDual f y + conjugate_function_strongDual ω y))
      (1 / (L : ℝ))
      (fun y ↦
        ((conjugate_function_strongDual f y + conjugate_function_strongDual ω y)).toReal) := by
  let _ := hf_convex
  -- Express strong convexity through the extended-real predicate.
  have hσ_pos : 0 < (1 / (L : ℝ)) := by
    positivity
  have hω_strong :
      is_strongly_convex_function (conjugate_function_strongDual ω) (1 / (L : ℝ)) := by
    refine is_strongly_convex_function_iff_strongConvexOn_toReal.mpr ?_
    refine ⟨hσ_pos, ?_, ?_⟩
    · intro y
      exact conjugate_function_ne_bot_of_proper ω hω_proper y
    · simpa using hω_star_strong
  have hf_star_convex : is_convex_function (conjugate_function_strongDual f) :=
    (conjugateFunctionStrongDual_closedConvex f).2
  have hf_star_ne_bot : ∀ y : StrongDual ℝ E, conjugate_function_strongDual f y ≠ ⊥ := by
    intro y
    exact conjugate_function_ne_bot_of_proper f hf_proper y
  have hsum_strong :
      is_strongly_convex_function
        (fun y : StrongDual ℝ E ↦
          conjugate_function_strongDual ω y + conjugate_function_strongDual f y)
        (1 / (L : ℝ)) := by
    exact
      is_strongly_convex_function_add_of_is_convex_function
        hω_strong hf_star_convex hf_star_ne_bot
  simpa [add_comm, add_left_comm, add_assoc] using
    strongConvexOn_toReal_of_is_strongly_convex_function hsum_strong

omit [FiniteDimensional ℝ E] in
/-- Precomposing a globally `L`-smooth bidual function with the canonical isometric
inclusion of the primal space preserves the smoothness constant. -/
private lemma isLSmoothOn_precomposeInclusionInDoubleDual
    (Φ : StrongDual ℝ (StrongDual ℝ E) → ℝ) (L : NNReal)
    (hΦ : is_l_smooth_on Φ Set.univ L) :
    is_l_smooth_on
      (fun x : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E x))
      Set.univ
      L := by
  exact is_l_smooth_on.comp_linearIsometry
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)) Φ L hΦ

/-- Evaluating the conjugate of the continuous-dual conjugate sum on the canonical bidual
image recovers the real part of the infimal convolution. -/
private lemma conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    (fun x : E ↦
      (conjugate_function_strongDual
        (fun y : StrongDual ℝ E ↦
          conjugate_function_strongDual f y + conjugate_function_strongDual ω y)
        (NormedSpace.inclusionInDoubleDual ℝ E x)).toReal) =
      fun x ↦ ((f □ ω) x).toReal := by
  -- Transport the conjugate supremum along the algebraic-to-continuous dual equivalence.
  funext x
  have hrange :
      Set.range
        (fun y : StrongDual ℝ E ↦
          ((y x : ℝ) : EReal) -
            (conjugate_function f (y : Module.Dual ℝ E) +
              conjugate_function ω (y : Module.Dual ℝ E))) =
      Set.range
        (fun y : Module.Dual ℝ E ↦
          ((y x : ℝ) : EReal) -
            (conjugate_function f y + conjugate_function ω y)) := by
    ext a
    constructor
    · rintro ⟨y, rfl⟩
      refine
        ⟨((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).symm y), ?_⟩
      simp
    · rintro ⟨y, rfl⟩
      refine ⟨LinearMap.toContinuousLinearMap y, ?_⟩
      simp
  have hvalue :
      conjugate_function_strongDual
          (fun y : StrongDual ℝ E ↦
            conjugate_function_strongDual f y + conjugate_function_strongDual ω y)
          (NormedSpace.inclusionInDoubleDual ℝ E x) =
        conjugate_function
          (conjugate_function f + conjugate_function ω)
          (Module.Dual.eval ℝ E x) := by
    -- The conjugate supremum is unchanged after identifying `E*` with `StrongDual ℝ E`.
    rw [conjugate_function_strongDual_apply, conjugate_function_apply, conjugate_function_apply]
    simpa using congrArg sSup hrange
  -- Rewrite the evaluated algebraic-dual conjugate as the infimal convolution.
  rw [hvalue]
  symm
  simpa using
    congrArg EReal.toReal
      (infimal_convolution.eq_conjugate_sum_apply
        f ω hf_proper hω_proper hf_closed hω_closed hf_convex hω_convex h_infimal_real x)

/-- Let `f` and `ω` be proper lower-semicontinuous convex extended-real functions with
everywhere finite infimal convolution and let `L > 0`. If the real part of the
continuous-dual Fenchel conjugate of `ω` is `(1 / L)`-strongly convex on its effective
domain, then the real part of `f □ ω` is globally `L`-smooth. -/
theorem infimal_convolution.toReal_is_l_smooth_of_conjugate_strongConvex
    (f ω : E → EReal) (L : NNReal) (hL_pos : 0 < L) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal))
    (hω_star_strong :
      StrongConvexOn
        (effective_domain (conjugate_function_strongDual ω))
        (1 / (L : ℝ))
        (fun y ↦ (conjugate_function_strongDual ω y).toReal)) :
    is_l_smooth_on (fun x ↦ ((f □ ω) x).toReal) Set.univ L := by
  -- Keep the proof on the conjugate-sum surface until the final rewrite back to `f □ ω`.
  let g : StrongDual ℝ E → EReal := fun y ↦
    conjugate_function_strongDual f y + conjugate_function_strongDual ω y
  have hσ_pos : 0 < (1 / (L : ℝ)) := by
    positivity
  have hg_proper : IsProperExtendedRealFunction g := by
    -- Properness comes from the already finite infimal convolution side.
    simpa [g] using
      sumConjugatesStrongDual_isProper
        f ω hf_proper hω_proper hf_convex hω_convex h_infimal_real
  have hg_closed : LowerSemicontinuous g :=
    (conjugateFunctionStrongDual_closedConvex f).1.ereal_add
      (conjugateFunctionStrongDual_closedConvex ω).1
  have hg_strong :
      StrongConvexOn
        (effective_domain g)
        (1 / (L : ℝ))
        (fun y ↦ (g y).toReal) := by
    -- Adding the convex conjugate of `f` preserves the strong-convexity modulus.
    simpa [g] using
      sumConjugatesStrongDual_strongConvexOn
        f ω L hL_pos hf_proper hω_proper hf_convex hω_star_strong
  have hsmooth_dual :
      is_l_smooth_on
        (fun z : StrongDual ℝ (StrongDual ℝ E) ↦
          (conjugate_function_strongDual g z).toReal)
        Set.univ
        (Real.toNNReal (1 / (1 / (L : ℝ)))) := by
    -- Strong convexity of the conjugate sum gives smoothness with reciprocal modulus.
    simpa [g] using
      conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn
        (σ := 1 / (L : ℝ)) hσ_pos g hg_proper hg_closed hg_strong
  have hsmooth_primal :
      is_l_smooth_on
        (fun x : E ↦
          (conjugate_function_strongDual g
            (NormedSpace.inclusionInDoubleDual ℝ E x)).toReal)
        Set.univ
        (Real.toNNReal (1 / (1 / (L : ℝ)))) := by
    -- Precompose with the canonical isometric inclusion `E → E**`.
    exact
      isLSmoothOn_precomposeInclusionInDoubleDual
        (Φ := fun z : StrongDual ℝ (StrongDual ℝ E) ↦
          (conjugate_function_strongDual g z).toReal)
        (L := Real.toNNReal (1 / (1 / (L : ℝ))))
        hsmooth_dual
  have hrewrite :
      (fun x : E ↦
        (conjugate_function_strongDual g
          (NormedSpace.inclusionInDoubleDual ℝ E x)).toReal) =
      fun x ↦ ((f □ ω) x).toReal := by
    -- Evaluate the bidual conjugate on the canonical image to recover the infimal convolution.
    simpa [g] using
      conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal
        f ω hf_proper hω_proper hf_closed hω_closed hf_convex hω_convex h_infimal_real
  have hL_real_pos : 0 < (L : ℝ) := hL_pos
  have hsmooth_const :
      Real.toNNReal (1 / (1 / (L : ℝ))) = L := by
    apply Subtype.ext
    change max (1 / (1 / (L : ℝ))) 0 = (L : ℝ)
    rw [max_eq_left (le_of_lt (by positivity))]
    field_simp [hL_real_pos.ne']
  simpa [hrewrite, hsmooth_const] using hsmooth_primal

end
