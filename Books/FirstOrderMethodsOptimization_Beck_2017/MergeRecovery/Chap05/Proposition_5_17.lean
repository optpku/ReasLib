import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_9
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance proposition517DualSeminormedAddCommGroup :
    SeminormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

local instance proposition517DualNormedSpace : NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] in
/- Helper for Proposition 5.17: precomposing an `L`-smooth bidual function with the canonical
isometric inclusion `E → E**` preserves the same smoothness constant. -/
private lemma source0_isLSmoothOn_precomposeInclusionInDoubleDual
    (Φ : StrongDual ℝ (StrongDual ℝ E) → ℝ) (L : NNReal)
    (hΦ : is_l_smooth_on Φ Set.univ L) :
    is_l_smooth_on
      (fun x : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E x))
      Set.univ
      L := by
  -- Route correction: use the canonical double-dual linear isometry instead of the old manual
  -- evaluation-map transport chain.
  rw [is_l_smooth_on_iff] at hΦ ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Differentiability passes through the continuous linear precomposition.
    exact
      (hΦ.1 (NormedSpace.inclusionInDoubleDual ℝ E x) (by simp)).comp x (by fun_prop)
  · intro x hx y hy
    have hx_comp :
        fderiv ℝ
            (fun z : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E z)) x =
          (fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E x)).comp
            (NormedSpace.inclusionInDoubleDual ℝ E) := by
      -- The chain rule computes the derivative of the linear-precomposed function explicitly.
      simpa using!
        ((hΦ.1 (NormedSpace.inclusionInDoubleDual ℝ E x) (by simp)).hasFDerivAt.comp x
          (by fun_prop :
            HasFDerivAt
              (fun z : E ↦ NormedSpace.inclusionInDoubleDual ℝ E z)
              (NormedSpace.inclusionInDoubleDual ℝ E) x)).fderiv
    have hy_comp :
        fderiv ℝ
            (fun z : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E z)) y =
          (fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E y)).comp
            (NormedSpace.inclusionInDoubleDual ℝ E) := by
      -- The same chain rule formula applies at `y`.
      simpa using!
        ((hΦ.1 (NormedSpace.inclusionInDoubleDual ℝ E y) (by simp)).hasFDerivAt.comp y
          (by fun_prop :
            HasFDerivAt
              (fun z : E ↦ NormedSpace.inclusionInDoubleDual ℝ E z)
              (NormedSpace.inclusionInDoubleDual ℝ E) y)).fderiv
    have hA_le : ‖NormedSpace.inclusionInDoubleDual ℝ E‖ ≤ 1 := by
      exact NormedSpace.inclusionInDoubleDual_norm_le ℝ E
    have hnorm_map :
        ‖NormedSpace.inclusionInDoubleDual ℝ E x -
            NormedSpace.inclusionInDoubleDual ℝ E y‖ = ‖x - y‖ := by
      -- The inclusion into the double dual is an isometry.
      simpa [map_sub] using!
        (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (x - y)
    calc
      ‖fderiv ℝ (fun z : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E z)) x -
          fderiv ℝ (fun z : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E z)) y‖ =
          ‖((fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E x) -
              fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E y)).comp
                (NormedSpace.inclusionInDoubleDual ℝ E))‖ := by
            rw [hx_comp, hy_comp]
            rfl
      _ ≤ ‖fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E x) -
            fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E y)‖ *
            ‖NormedSpace.inclusionInDoubleDual ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E x) -
            fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E y)‖ := by
            nlinarith [norm_nonneg
              (fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E x) -
                fderiv ℝ Φ (NormedSpace.inclusionInDoubleDual ℝ E y))]
      _ ≤ (L : ℝ) *
            ‖NormedSpace.inclusionInDoubleDual ℝ E x -
              NormedSpace.inclusionInDoubleDual ℝ E y‖ :=
          hΦ.2 _ (by simp) _ (by simp)
      _ = (L : ℝ) * ‖x - y‖ := by rw [hnorm_map]

/- Identity clause for Proposition 5.17: if `f` and `ω` are proper closed convex
extended-real-valued functions,
and `f □ ω` is everywhere finite, then their infimal convolution equals the primal-side conjugate
of the sum of the conjugates. This is the owner-level rendering of the textbook identity
`f □ ω = (f^* + ω^*)^*`, with the bidual conjugate transported back to `E` by the canonical
equivalence `Module.evalEquiv ℝ E`. The explicit finiteness hypothesis keeps the proposition on the
same source-faithful surface as the chapter's canonical owner theorem. -/
theorem proper_closed_convex_infimal_convolution_eq_dual_conjugate_sum_conjugates
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    (infimal_convolution f ω : E → EReal) =
      conjugate_function (conjugate_function f + conjugate_function ω) ∘ Module.evalEquiv ℝ E :=
    by
  let _ := hf_closed
  let _ := hω_closed
  -- Route correction: prove the primal infimal convolution is proper, closed, and convex from the
  -- everywhere-finite hypothesis, then identify it with its biconjugate.
  have h_infimal_convex : is_convex_function (f □ ω) := by
    exact
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isConvex_ofConvexEReal")
        f ω hf_convex hω_convex hf_proper.ne_bot hω_proper.ne_bot
  have h_infimal_closed : LowerSemicontinuous (f □ ω) := by
    exact
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.lowerSemicontinuous_of_isConvex_realValued")
        (f □ ω) h_infimal_convex h_infimal_real
  have h_infimal_proper : IsProperExtendedRealFunction (f □ ω) := by
    exact (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isProper_of_realValued") f ω h_infimal_real
  have h_infimal_biconjugate : (f □ ω) = biconjugate_function (f □ ω) := by
    simpa using
      (biconjugate_function_eq_self_of_proper_closed_convex
        (f □ ω) h_infimal_proper h_infimal_closed h_infimal_convex).symm
  -- Replace the inner conjugate of the biconjugate using the Chapter 4 infimal-convolution rule.
  calc
    (f □ ω) = biconjugate_function (f □ ω) := h_infimal_biconjugate
    _ =
        conjugate_function
          (conjugate_function f + conjugate_function ω)
          ∘ Module.evalEquiv ℝ E := by
            ext x
            rw [biconjugate_function]
            rw [conjugate_function_infimal_convolution_eq_add_of_proper
              f ω hf_proper hω_proper]
            simp [Function.comp]

/- Pointwise companion to Proposition 5.17 (1), spelling the bidual pullback as evaluation at
`Module.Dual.eval ℝ E x`. -/
theorem proper_closed_convex_infimal_convolution_eq_dual_conjugate_sum_conjugates_apply
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) (x : E) :
    (f □ ω) x =
      conjugate_function
        (conjugate_function f + conjugate_function ω)
        (Module.Dual.eval ℝ E x) := by
  simpa using congrArg (fun h : E → EReal ↦ h x)
    (proper_closed_convex_infimal_convolution_eq_dual_conjugate_sum_conjugates
      f ω hf_proper hω_proper hf_closed hω_closed hf_convex hω_convex h_infimal_real)

/- Helper for Proposition 5.17: evaluating the conjugate of the continuous-dual conjugate sum on
the canonical double-dual image of `x` recovers `(f □ ω) x`. -/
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
  -- Rewrite both conjugate surfaces as the same supremum after transporting the domain by
  -- `LinearMap.toContinuousLinearMap`, then invoke clause (1).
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
  -- Finish by rewriting the algebraic-dual conjugate through clause (1).
  rw [hvalue]
  symm
  simpa using
    congrArg EReal.toReal
      (proper_closed_convex_infimal_convolution_eq_dual_conjugate_sum_conjugates_apply
        f ω hf_proper hω_proper hf_closed hω_closed hf_convex hω_convex h_infimal_real x)

/- Proposition 5.17: if `f` and `ω` are proper closed convex extended-real-valued functions
and the continuous-dual Fenchel conjugate `ω^*` is `(1 / L)`-strongly convex, then the real-valued
infimal convolution `x ↦ ((f □ ω) x).toReal` is globally `L`-smooth, provided `f □ ω` is
everywhere finite. This is the canonical continuous-dual formulation of the textbook clause that
`ω^*` being `(1 / L)`-strongly convex, equivalently `ω` being `L`-smooth, implies `f □ ω` is
`L`-smooth; the explicit finiteness assumption keeps the global `toReal` surface faithful to the
chapter's owner theorem. -/
theorem source0_infimal_convolution_toReal_is_l_smooth_of_conjugate_strongConvex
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
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_isProper")
        f ω hf_proper hω_proper hf_convex hω_convex h_infimal_real
  have hg_closed : LowerSemicontinuous g := by
    -- Closedness is inherited termwise from the continuous-dual conjugates.
    refine
      ((conjugateFunctionStrongDual_closedConvex f).1).add'
        ((conjugateFunctionStrongDual_closedConvex ω).1) ?_
    intro y
    simpa [g] using
      (EReal.continuousAt_add
        (p := (conjugate_function_strongDual f y, conjugate_function_strongDual ω y))
        (Or.inr (conjugate_function_ne_bot_of_proper ω hω_proper y))
        (Or.inl (conjugate_function_ne_bot_of_proper f hf_proper y)))
  have hg_strong :
      StrongConvexOn
        (effective_domain g)
        (1 / (L : ℝ))
        (fun y ↦ (g y).toReal) := by
    -- Lemma 5.20 preserves the strong-convexity modulus after adding the convex conjugate of `f`.
    simpa [g] using
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_strongConvexOn")
        f ω L hL_pos hf_proper hω_proper hf_convex hω_star_strong
  have hsmooth_dual :
      is_l_smooth_on
        (fun z : StrongDual ℝ (StrongDual ℝ E) ↦
          (conjugate_function_strongDual g z).toReal)
        Set.univ
        (Real.toNNReal (1 / (1 / (L : ℝ)))) := by
    -- This is exactly Theorem 5.26 applied to the conjugate sum `g`.
    simpa [g] using
      is_l_smooth_on_toReal_conjugate_function_strongDual_of_proper_closed_strongConvexOn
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
      source0_isLSmoothOn_precomposeInclusionInDoubleDual
        (Φ := fun z : StrongDual ℝ (StrongDual ℝ E) ↦
          (conjugate_function_strongDual g z).toReal)
        (L := Real.toNNReal (1 / (1 / (L : ℝ))))
        hsmooth_dual
  have hrewrite :
      (fun x : E ↦
        (conjugate_function_strongDual g
          (NormedSpace.inclusionInDoubleDual ℝ E x)).toReal) =
      fun x ↦ ((f □ ω) x).toReal := by
    -- Clause (1) identifies the bidual conjugate surface with the target infimal convolution.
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
