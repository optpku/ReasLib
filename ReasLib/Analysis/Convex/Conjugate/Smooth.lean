module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.Conjugate.StrongDual
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Topology.Instances.EReal.Function
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Asymptotics.Lemmas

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

end conjugate_function_strongDual

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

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

end conjugate_function_primal
