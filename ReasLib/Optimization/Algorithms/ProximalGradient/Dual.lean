module

public import ReasLib.Analysis.Convex.Conjugate.Smooth
public import ReasLib.Analysis.Optimization.AffineProximal
public import ReasLib.Optimization.Proximal.Moreau
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import ReasLib.Optimization.Algorithms.ProximalGradient.Trajectory
public import ReasLib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

universe u v

noncomputable section

open scoped Gradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operator-norm smoothness bound `‖A‖² / σ` for a positive parameter `σ`. -/
def dual_based_proximal_gradient_dual_lipschitz_constant
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) : ℝ :=
  ‖A‖ ^ (2 : ℕ) / (σ : ℝ)

/-- The dual smoothness bound equals `‖A‖² / σ`. -/
theorem dual_based_proximal_gradient_dual_lipschitz_constant_eq
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ =
      ‖A‖ ^ (2 : ℕ) / (σ : ℝ) :=
  rfl

/-- An admissible constant parameter for the dual proximal-gradient method is a positive real
`L` satisfying the lower bound `L_F = ‖A‖² / σ ≤ L`. -/
abbrev DualBasedProximalGradientDualStepsizeParameter
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) :=
  { L : Set.Ioi (0 : ℝ) // dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) }

namespace DualBasedProximalGradientDualStepsizeParameter

/-- Every admissible dual proximal-gradient parameter satisfies `‖A‖² / σ ≤ L`. -/
theorem lower_bound
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) :=
  L.2

end DualBasedProximalGradientDualStepsizeParameter

/-- The admissible next dual iterates from `y^k` are the proximal points of `(1 / L) G` at the
forward-gradient point `y^k - (1 / L) gradF(y^k)`, where `gradF` represents the gradient of the
smooth term `F`. -/
def dual_based_proximal_gradient_dual_step
    (G : V → EReal) (gradF : V → V) (L : Set.Ioi (0 : ℝ)) (yk : V) : Set V :=
  prox[((((1 / (L : ℝ) : ℝ) : EReal) • G))] (yk - (1 / (L : ℝ) : ℝ) • gradF yk)

/-- A point belongs to the dual proximal-gradient step set exactly when it is a proximal point of
`(1 / L) G` at `y^k - (1 / L) gradF(y^k)`. -/
@[simp] theorem mem_dual_based_proximal_gradient_dual_step_iff
    {G : V → EReal} {gradF : V → V} {L : Set.Ioi (0 : ℝ)} {yk yNext : V} :
    yNext ∈ dual_based_proximal_gradient_dual_step G gradF L yk ↔
      yNext ∈ prox[((((1 / (L : ℝ) : ℝ) : EReal) • G))]
        (yk - (1 / (L : ℝ) : ℝ) • gradF yk) :=
  Iff.rfl

/-- An initialized dual proximal-gradient trajectory starts at `y0` and follows the
proximal-gradient recursion for `F + G` with a constant positive parameter at least `‖A‖² / σ`. -/
structure is_dual_based_proximal_gradient_dual_trajectory
    (F G : V → EReal) [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ)
    (y : ℕ → V) (y0 : V) : Prop where
  zero_eq : y 0 = y0
  trajectory : is_proximal_gradient_trajectory F G y (fun _ ↦ (L : Set.Ioi (0 : ℝ)))

/-- A dual proximal-gradient trajectory starts from the prescribed initial point `y^0 = y0`. -/
theorem is_dual_based_proximal_gradient_dual_trajectory_zero
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    y 0 = y0 :=
  h.zero_eq

/-- At every iteration, a dual proximal-gradient trajectory lies in the interior of the
effective domain of `F` and satisfies the constant-parameter proximal-gradient update. -/
theorem is_dual_based_proximal_gradient_dual_trajectory_step
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0)
    (k : ℕ) :
    y k ∈ interior (effective_domain F) ∧
      y (k + 1) ∈ proximal_gradient_step F G (y k) (L : Set.Ioi (0 : ℝ)) :=
  h.trajectory k

namespace is_dual_based_proximal_gradient_dual_trajectory

/-- The `k`th iterate of an initialized dual proximal-gradient trajectory, viewed as a point
of the interior of the effective domain of its smooth objective. -/
def iterate
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) (k : ℕ) :
    interior (effective_domain F) :=
  proximal_gradient_trajectory_iterate h.trajectory k

/-- The underlying value of the interior-domain iterate is the original sequence value. -/
@[simp] theorem iterate_val
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) (k : ℕ) :
    (h.iterate k).val = y k :=
  rfl

end is_dual_based_proximal_gradient_dual_trajectory

end

section

variable {V : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The dual step with the canonical gradient of `F` equals the proximal-gradient step
for the composite objective `F + G`. -/
theorem dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step
    (F G : V → EReal) (L : Set.Ioi (0 : ℝ))
    (yk : V) :
    dual_based_proximal_gradient_dual_step
        G
        (fun y : V ↦ ∇ (fun z : V ↦ (F z).toReal) y)
        L
        yk =
      proximal_gradient_step F G yk L :=
  rfl

/-- An initialized dual proximal-gradient trajectory is a proximal-gradient trajectory
with the same constant parameter. -/
theorem is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V → EReal} {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    is_proximal_gradient_trajectory F G y (fun _ ↦ (L : Set.Ioi (0 : ℝ))) :=
  h.trajectory

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reciprocal parameter `σ⁻¹` is an admissible dual proximal-gradient stepsize for the
identity map. -/
theorem dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound
    (σ : Set.Ioi (0 : ℝ)) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (ContinuousLinearMap.id ℝ E) σ ≤ (σ : ℝ)⁻¹ := by
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq]
  have hid_norm_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hid_sq_le : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E), hid_norm_le]
  have hσ : 0 < (σ : ℝ) := σ.2
  have hdiv : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) / (σ : ℝ) ≤ 1 / (σ : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hid_sq_le (inv_nonneg.mpr hσ.le)
  simpa [one_div] using hdiv

/-- The canonical admissible dual proximal-gradient stepsize parameter for the identity map is
the reciprocal value `σ⁻¹`. -/
abbrev dual_based_proximal_gradient_identity_stepsize_parameter
    (σ : Set.Ioi (0 : ℝ)) :
    DualBasedProximalGradientDualStepsizeParameter
      (ContinuousLinearMap.id ℝ E) σ :=
  ⟨⟨(σ : ℝ)⁻¹, inv_pos.mpr (show 0 < (σ : ℝ) from σ.2)⟩,
    dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound σ⟩

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- For the diagonal duplication operator `𝒜(z) = (z, …, z)`, the dual proximal-gradient
smoothness bound satisfies `L = ‖𝒜‖² / σ = p / σ` for every positive parameter `σ`. -/
@[simp] theorem dual_block_duplication_fdpg_lipschitz_constant_eq
    (σ : Set.Ioi (0 : ℝ)) (p : ℕ) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (dual_block_duplication E p) σ =
      (p : ℝ) / (σ : ℝ) := by
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq, dual_block_duplication_opNorm_sq]

end

namespace DualProximalGradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gradient of a shifted adjoint pullback of a strongly convex function’s primal conjugate
is the linear image of the conjugate gradient at the shifted point. -/
lemma gradient_shiftedConjugate
    (σ : Set.Ioi (0 : ℝ)) (f : E → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (v : V) :
    ∇ (fun z : V ↦ (((conjugate_function_primal f) (A.adjoint z + b)).toReal)) v =
      A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) := by
  let fStarReal : E → ℝ := fun x ↦ (((conjugate_function_primal f) x).toReal)
  let AadjMap : V →L[ℝ] E := A.adjoint.toContinuousLinearMap
  have hdiffFStar : DifferentiableAt ℝ fStarReal (A.adjoint v + b) := by
    -- Global smoothness gives differentiability of the primal conjugate.
    simpa [fStarReal] using
      (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
        σ f hf_proper hf_closed hf_strong).1
        (A.adjoint v + b)
        (by simp)
  have hdiffShifted : DifferentiableAt ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v) := by
    -- Recenter the differentiability statement at the shifted point `A.adjoint v + b`.
    rw [differentiableAt_comp_add_right b]
    simpa [fStarReal] using hdiffFStar
  have hderiv :
      fderiv ℝ (fun z : V ↦ fStarReal (A.adjoint z + b)) v =
        (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap := by
    -- Differentiate the composite `z ↦ fStarReal (A.adjoint z + b)` via the linear pullback
    -- `A.adjoint` and the shifted conjugate surface.
    change fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap
    have hcomp :
        fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
          (fderiv ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v)).comp AadjMap := by
      simpa [AadjMap] using (hdiffShifted.hasFDerivAt.comp v AadjMap.hasFDerivAt).fderiv
    rw [hcomp, fderiv_comp_add_right b]
  have hgradMap :
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap =
        (InnerProductSpace.toDual ℝ V)
          (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) := by
    -- Identify the Fréchet derivative with the Riesz image of the pushed-forward gradient.
    have hgradAt := hdiffFStar.hasGradientAt
    have hFDerivAt := hgradAt.hasFDerivAt
    have hgradFStar :
        fderiv ℝ fStarReal (A.adjoint v + b) =
          (InnerProductSpace.toDual ℝ E)
            (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) := by
      simpa [fStarReal] using hFDerivAt.fderiv
    ext y
    calc
      ((fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap) y
          = fderiv ℝ fStarReal (A.adjoint v + b) (AadjMap y) := by
              rfl
      _ = fderiv ℝ fStarReal (A.adjoint v + b) (A.adjoint y) := by
            simp [AadjMap]
      _ = inner ℝ (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) (A.adjoint y) := by
            rw [hgradFStar, InnerProductSpace.toDual_apply_apply]
      _ = inner ℝ (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) y := by
            rw [LinearMap.adjoint_inner_right]
      _ =
          (InnerProductSpace.toDual ℝ V)
            (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) y := by
            rfl
  -- Convert the derivative identity back to the corresponding gradient formula.
  simpa [gradient, fStarReal] using
    congrArg ((InnerProductSpace.toDual ℝ V).symm) (hderiv.trans hgradMap)

/-- The proximal set of a reciprocal-scaled conjugate precomposed with negation is the
negated image of the conjugate proximal set at the negated base point. -/
lemma prox_negConjugate
    (g : V → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) (L : Set.Ioi (0 : ℝ)) (w : V) :
    prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))] w =
      (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] (-w) := by
  let gScaled : V → EReal := (((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g))
  let φ : V →ᴬ[ℝ] V := (-ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  have hgConjProper : IsProperExtendedRealFunction (conjugate_function_primal g) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  have hgScaledProper : IsProperExtendedRealFunction gScaled :=
    (scaled_function_proper_closed_convex_of_pos (conjugate_function_primal g)
      hgConjProper
      ((conjugateFunctionStrongDual_closedConvex g).1.comp
        (InnerProductSpace.toDual ℝ V).continuous)
      (is_convex_function_precompose_affineMap
        (conjugateFunctionStrongDual_closedConvex g).2
        (InnerProductSpace.toDual ℝ V).toLinearMap.toAffineMap)
      ⟨1 / (L : ℝ), show 0 < 1 / (L : ℝ) from div_pos zero_lt_one L.2⟩).1
  have hφ :
      φ.contLinear ∘L ContinuousLinearMap.adjoint φ.contLinear = (1 : ℝ) • (1 : V →L[ℝ] V) := by
    -- The negation map is an isometry, so composing it with its adjoint gives the identity.
    ext z
    simp [φ]
  calc
    prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))] w
        = prox[gScaled ∘ φ] w := by
            congr 1
    _ =
        (fun z : V ↦ w + ((1 : ℝ)⁻¹ • ContinuousLinearMap.adjoint φ.contLinear) (z - φ w)) ''
          prox[((1 : EReal) • gScaled)] (φ w) := by
            simpa using
              proximal_mapping_precompose_continuousAffineMap
                gScaled hgScaledProper φ 1 zero_lt_one hφ w
    _ = (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] (-w) := by
      -- Simplify the affine correction for the special affine map `φ = -id`.
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simp [φ]
      · rintro ⟨z, hz, hy⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simpa [φ] using hy

/-- A point belongs to the negated reciprocal-scaled conjugate proximal set exactly when a
proximal point of the positively scaled primal function yields the affine update. -/
lemma mem_negConjugateProx_iff
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (v yNext : V) (L : Set.Ioi (0 : ℝ))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] ((1 / (L : ℝ) : ℝ) • A x - v) ↔
      ∃ p ∈ prox[(((L : ℝ) : EReal) • g)] (A x - (L : ℝ) • v),
        yNext = v - (1 / (L : ℝ)) • A x + (1 / (L : ℝ)) • p := by
  rcases scaled_function_proper_closed_convex_of_pos g hg_proper hg_closed hg_convex L with
    ⟨hgScaledProper, hgScaledClosed, hgScaledConvex⟩
  rcases prox_eq_singleton_of_proper_closed_convex
      (((L : EReal) • g)) hgScaledProper hgScaledClosed hgScaledConvex
      (A x - (L : ℝ) • v) with
    ⟨p, hpSingleton⟩
  have hdualSingleton :=
    dual_moreau_prox_eq_singleton
      g hg_proper hg_closed hg_convex L (A x - (L : ℝ) • v) p hpSingleton
  have hbase :
      ((L : ℝ)⁻¹ • (A x - (L : ℝ) • v)) = ((1 / (L : ℝ) : ℝ) • A x - v) := by
    -- Normalize the Moreau base point into the forward point.
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    rw [smul_sub, smul_smul]
    simp [one_div, hL]
  have hdualSingletonBase :
      prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] ((1 / (L : ℝ) : ℝ) • A x - v) =
        {((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} := by
    simpa [hbase] using hdualSingleton
  have hnegResidual :
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p)) =
        v - (1 / (L : ℝ) : ℝ) • A x + (1 / (L : ℝ) : ℝ) • p := by
    -- Expand the negated Moreau residual into the affine dual update.
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    calc
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))
          = (L : ℝ)⁻¹ • p - (L : ℝ)⁻¹ • (A x - (L : ℝ) • v) := by
              rw [smul_sub, neg_sub]
      _ = v - (1 / (L : ℝ) : ℝ) • A x + (1 / (L : ℝ) : ℝ) • p := by
            rw [smul_sub, smul_smul]
            simp [one_div, hL, sub_eq_add_neg, add_left_comm, add_comm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huSingleton :
        u = (L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p) := by
      have : u ∈ ({((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} : Set V) := by
        rw [hdualSingletonBase] at hu
        exact hu
      simpa using this
    -- Express the transported Moreau singleton by its proximal witness.
    refine ⟨p, ?_, ?_⟩
    · have hpMem : p ∈ ({p} : Set V) := by simp
      simp [hpSingleton]
    · simp [huSingleton, hnegResidual]
  · intro hy
    -- Rewrite the unique proximal witness as the transported Moreau residual.
    rcases hy with ⟨p', hp', hyEq⟩
    have hp'Eq : p' = p := by
      have : p' ∈ ({p} : Set V) := by
        simpa [hpSingleton] using hp'
      simpa using this
    refine ⟨(L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p), ?_, ?_⟩
    · rw [hdualSingletonBase]
      simp
    · simp [hyEq, hp'Eq, hnegResidual]

/-- The dual proximal-gradient step for a shifted adjoint conjugate and a negated conjugate
is characterized by a primal proximal witness and its affine dual update. -/
theorem mem_shiftedDualStep_iff
    (σ : Set.Ioi (0 : ℝ)) (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) (y v : V) (L : Set.Ioi (0 : ℝ)) :
    y ∈ dual_based_proximal_gradient_dual_step
      (fun z : V ↦ (conjugate_function_primal g) (-z))
      (fun w ↦ ∇ (fun z : V ↦ (((conjugate_function_primal f) (A.adjoint z + b)).toReal)) w)
      L
      v ↔
      ∃ p ∈ prox[(((L : ℝ) : EReal) • g)] (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) - (L : ℝ) • v),
        y = v - (1 / (L : ℝ)) • A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) + (1 / (L : ℝ)) • p := by
  -- Rewrite the dual-step owner into the explicit proximal point at the forward-gradient base.
  rw [mem_dual_based_proximal_gradient_dual_step_iff]
  -- Normalize the shifted conjugate gradient into `A` applied to the canonical primal point.
  rw [gradient_shiftedConjugate σ f A b hf_proper hf_closed hf_strong v]
  -- Transport the proximal mapping of `z ↦ (conjugate_function_primal g) (-z)` through the involution `u ↦ -u`.
  change y ∈
      prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))]
        (v - (1 / (L : ℝ) : ℝ) • A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) ↔ _
  rw [prox_negConjugate g hg_proper hg_convex L]
  -- Express the Moreau decomposition by its proximal witness.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    mem_negConjugateProx_iff
      g
      A
      (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))
      v
      y
      L
      hg_proper
      hg_closed
      hg_convex

end

end DualProximalGradient
