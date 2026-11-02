import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Convex.StrongConvexity
import Mathlib.Analysis.Normed.Module.DoubleDual
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_22
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_24
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

-- Bound typeclass search for strong-dual norm instances in this module.
set_option synthInstance.maxHeartbeats 200000

universe u

noncomputable section

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Helper for Theorem 5.26 direct proof repair: a strongly convex extended-real-valued function
is convex in the Chapter 2 source-facing sense. -/
private lemma isConvexFunction_of_isStronglyConvex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    is_convex_function f := by
  -- The real-valued strong-convex owner immediately implies convexity of the same restriction.
  refine (is_convex_function_iff_convexOn_toReal (f := f) (fun x _ ↦ hf.ne_bot x)).2 ?_
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  exact hstrict.convexOn

omit [FiniteDimensional ℝ E] in
/- Helper for Theorem 5.26 direct proof repair: one subgradient witness for a strongly convex
function yields the quadratic lower support bound needed for coercivity. -/
#check (_root_.strongConvexSubgradientLowerBound :
    ∀ {f : E → EReal} {σ : ℝ}, (0 < σ) → (∀ z, f z ≠ ⊥) →
      StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal) →
      ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
        f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal))

/- Helper for Theorem 5.26 direct proof repair: a strong-convexity subgradient bound makes every
real sublevel set bounded. -/
#check (_root_.boundedRealSublevelSets_of_stronglyConvexSubgradient :
    ∀ {f : E → EReal} {σ : ℝ}, is_strongly_convex_function f σ →
      ∀ (x0 : E), x0 ∈ effective_domain f → ∀ {g : Module.Dual ℝ E}, g ∈ ∂f(x0) →
        ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)})

omit [FiniteDimensional ℝ E] in
/-- Helper for Theorem 5.26 direct proof repair: for a convex real-valued function on `Set.univ`,
the Fréchet derivative at a differentiability point is a continuous-dual subgradient. -/
lemma fderiv_mem_subdifferentialAt_of_convexOn_univ
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    fderiv ℝ f x ∈ subdifferentialAt f x := by
  -- Rewrite the owner-set membership to the real-valued subgradient inequality.
  rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_coe_iff]
  intro y
  by_cases hxy : x = y
  · -- On the diagonal, the affine support inequality is an equality.
    subst y
    simp
  · let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
    have hφ_convex : ConvexOn ℝ Set.univ φ := by
      -- Restrict convexity of `f` to the line through `x` and `y`.
      simpa [φ] using! (hf_convex.comp_affineMap (AffineMap.lineMap x y))
    have hφ_deriv :
        HasDerivAt φ (fderiv ℝ f x (y - x)) 0 := by
      -- The derivative along the line is the Fréchet derivative applied to the displacement.
      simpa [φ, AffineMap.lineMap_apply_zero] using!
        hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
          0
          AffineMap.hasDerivAt_lineMap
          (AffineMap.lineMap_apply_zero x y).symm
    have hderiv_le_slope :
        fderiv ℝ f x (y - x) ≤ slope φ 0 1 := by
      -- Convexity on the line bounds the secant slope from below by the derivative at `0`.
      simpa [hφ_deriv.deriv] using
        (hφ_convex.deriv_le_slope (x := 0) (y := 1) (by simp) (by simp) zero_lt_one
          hφ_deriv.differentiableAt)
    have hslope :
        slope φ 0 1 = f y - f x := by
      -- Evaluating the line map at `0` and `1` recovers the endpoint values.
      simp [φ, slope_def_field]
    have hsupport : fderiv ℝ f x (y - x) ≤ f y - f x := by
      simpa [hslope] using hderiv_le_slope
    calc
      f x + fderiv ℝ f x (y - x) = fderiv ℝ f x (y - x) + f x := by ring
      _ ≤ f x + (f y - f x) := by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hsupport (f x)
      _ = f y := by ring

/-- Helper for Theorem 5.26 direct proof repair: if `a + b = 1`, then the weighted sum
`a * A² + b * B²` dominates `a * b * (A + B)²`. -/
private lemma weightedSqNorm_lowerBound
    {a b A B : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b = 1) :
    a * A ^ (2 : ℕ) + b * B ^ (2 : ℕ) ≥ a * b * (A + B) ^ (2 : ℕ) := by
  -- The scalar identity `(a * A - b * B)^2 ≥ 0` is exactly the needed weighted estimate.
  have hb_eq : b = 1 - a := by
    linarith
  rw [hb_eq]
  nlinarith [sq_nonneg (a * A - (1 - a) * B)]

/-- Helper for Theorem 5.26 direct proof repair: smoothness of `f` gives a quadratic lower support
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
      existsUnitDualNormWitnessOfPos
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
/-- Helper for Theorem 5.26 direct proof repair: every finite conjugate value admits an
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
      conjugate_function_ne_bot f.toEReal hf_proper y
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

/-- Theorem 5.26 direct proof repair (1): if `f : E → ℝ` is convex and `(1 / σ)`-smooth on
`Set.univ`, then its
Fenchel conjugate on `StrongDual ℝ E` is `σ`-strongly convex on its effective domain. -/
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
        conjugate_function_ne_bot f.toEReal hf_proper z
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x, hxε⟩ :=
      approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual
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
        conjugateStrongDual_lowerBound_of_smoothBasepoint
          (σ := σ) hσ hf_smooth x y₁
      rw [ge_iff_le, hy₁_eq] at hlower
      exact_mod_cast hlower
    have h₂ :
        y₂ x - f x + q₂ ≤ (g y₂).toReal := by
      -- The same lower-support estimate controls the second endpoint at the same primal point.
      have hlower :=
        conjugateStrongDual_lowerBound_of_smoothBasepoint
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
        weightedSqNorm_lowerBound ha hb hab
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

/- If `f : E → EReal` is proper, closed, and `σ`-strongly convex, then its Fenchel conjugate on
`StrongDual ℝ E` is finite everywhere. -/
#check (_root_.conjugate_function_finite_of_proper_closed_strongConvexOn :
    ∀ (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)),
    ∀ y : StrongDual ℝ E,
      conjugate_function_strongDual f y ≠ ⊥ ∧ conjugate_function_strongDual f y < ⊤)

/- Theorem 5.26 (2): if `f : E → EReal` is proper, closed, and `σ`-strongly convex, then the
real-valued Fenchel conjugate on `StrongDual ℝ E` is `(1 / σ)`-smooth on `Set.univ`. -/
#check (conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn :
    ∀ (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)),
    is_l_smooth_on
      (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f y).toReal)
      Set.univ
      (Real.toNNReal (1 / σ)))

end
