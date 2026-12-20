/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Topology.Instances.EReal.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.Distance
public import Mathlib.Analysis.Convex.Deriv
public import ReasLib.Analysis.Calculus.LineMap
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Convex.StrongConvex

/-!
# Bregman distances and potentials

The Bregman distance is the error in the affine approximation to the real part
of a potential at the second point. Convexity gives nonnegativity under the
differentiability hypotheses, strict convexity gives positivity off the
diagonal, and strong convexity gives a quadratic lower bound. The three-point
identity expresses a difference of distances as a gradient pairing, as used
in mirror descent.

`IsBregmanPotentialOn` packages the regularity and strong convexity conditions
on a potential. Adding an extended-real indicator restricts its effective
domain to the feasible set and preserves strong convexity there.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 9 and 10.
-/

public section

universe u
noncomputable section
open scoped Gradient

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The totalized real-valued Bregman distance associated with an extended-real potential,
formed from its real parts and the gradient at the second argument. -/
def bregmanDistance (ω : E → EReal) (x y : E) : ℝ :=
  (ω x).toReal - (ω y).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) y) (x - y)

notation "B[" ω "]" => bregmanDistance ω
notation "B[" ω "]" => bregmanDistance (Function.toEReal ω)

/-- The defining formula for the Bregman distance. -/
@[simp] theorem bregmanDistance_def (ω : E → EReal) (x y : E) :
    B[ω] x y =
      (ω x).toReal - (ω y).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) y) (x - y) := by
  rfl


/-- For three points, the gradient-difference pairing plus the direct Bregman distance equals
the sum of the two Bregman distances through the intermediate point. -/
theorem bregmanDistance_three_point_add (ω : E → EReal) (u a b : E) :
    inner ℝ ((∇ (fun z ↦ (ω z).toReal) b) - (∇ (fun z ↦ (ω z).toReal) a)) (u - a) +
      B[ω] u b = B[ω] u a + B[ω] a b := by
  rw [bregmanDistance_def, bregmanDistance_def, bregmanDistance_def]
  have hsplit : u - b = (u - a) + (a - b) := by abel
  rw [hsplit, inner_add_right, inner_sub_left]
  ring

/-- Strong convexity of the real part of a potential bounds the Bregman distance from below
by half the modulus times the squared displacement. The base point is a differentiability point
and both points lie in the strong convexity set. -/
theorem bregmanDistance_lower_quadratic_bound_of_strongConvexOn
    {ω : E → EReal} {C : Set E} {σ : ℝ} {a b : E}
    (hω : StrongConvexOn C σ (fun z ↦ (ω z).toReal))
    (ha : a ∈ C) (hb : b ∈ C)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) b) :
    (σ / 2) * ‖a - b‖ ^ 2 ≤ B[ω] a b := by
  have hs := hω.firstOrder_of_hasFDerivAt hdiff.hasGradientAt.hasFDerivAt hb ha
  rw [InnerProductSpace.toDual_apply_apply] at hs
  rw [bregmanDistance_def]
  linarith

/-- If the potential has gradients `ωa` at `a` and `ωb` at `b`, the associated
three-point identity for the Bregman distance is
`⟪ωb - ωa, c - a⟫ = B_ω(c, a) + B_ω(a, b) - B_ω(c, b)`. -/
theorem bregman_three_point_identity
    {ω : E → EReal} {a b c : E} {ωa ωb : E}
    (ha : HasGradientAt (fun x ↦ (ω x).toReal) ωa a)
    (hb : HasGradientAt (fun x ↦ (ω x).toReal) ωb b) :
    inner ℝ (ωb - ωa) (c - a) =
      B[ω] c a + B[ω] a b - B[ω] c b := by
  rw [bregmanDistance_def, bregmanDistance_def, bregmanDistance_def, ha.gradient, hb.gradient]
  have hcb : c - b = (c - a) + (a - b) := by
    abel
  rw [hcb, inner_add_right, inner_sub_left]
  ring

/-- The Bregman distance of a point from itself is zero. -/
@[simp] theorem bregmanDistance_self_eq_zero (ω : E → EReal) (x : E) :
    B[ω] x x = 0 := by
  rw [bregmanDistance_def]
  simp

/-- If two arguments coincide, their Bregman distance is zero. -/
theorem bregmanDistance_eq_zero_of_eq (ω : E → EReal) {x y : E} (hxy : x = y) :
    B[ω] x y = 0 := by
  subst hxy
  simp

/-- For a real-valued potential, the Bregman distance has the usual real formula. -/
@[simp] theorem bregmanDistance_apply_real (ω : E → ℝ) (x y : E) :
    B[ω] x y = ω x - ω y - inner ℝ (∇ ω y) (x - y) := by
  simp [bregmanDistance, Function.toEReal]

section

/-- For a real-valued potential on `ℝ`, the Bregman distance specializes to the
one-variable derivative formula `ω x - ω y - ω' y * (x - y)`. -/
@[simp] theorem bregmanDistance_apply_real_deriv (ω : ℝ → ℝ) (x y : ℝ) :
    B[ω] x y = ω x - ω y - deriv ω y * (x - y) := by
  rw [bregmanDistance_apply_real]
  rw [gradient_eq_deriv']
  rw [show inner ℝ (deriv ω y) (x - y) = deriv ω y * (x - y) by
    simpa using (RCLike.inner_apply' (deriv ω y) (x - y) :
      inner ℝ (deriv ω y) (x - y) = (starRingEnd ℝ) (deriv ω y) * (x - y))]

end

end

section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Bregman potential on `C` with modulus `σ` is proper, lower semicontinuous, convex,
differentiable on the subdifferential domain, finite on `C`, and strongly convex there. -/
class IsBregmanPotentialOn (ω : E → EReal) (C : Set E) (σ : ℝ) : Prop
    extends IsProperExtendedRealFunction ω where
  closed : LowerSemicontinuous ω
  convex : is_convex_function ω
  differentiableOn_subdifferential_domain :
    DifferentiableOn ℝ (fun x ↦ (ω x).toReal) (subdifferential_domain ω)
  subset_effective_domain : C ⊆ effective_domain ω
  sigma_pos : 0 < σ
  strongConvexOn : StrongConvexOn C σ (fun x ↦ (ω x).toReal)

/-- A Bregman potential of modulus one on the effective domain of a proper penalty remains
a potential of modulus one on the effective domain after positive reciprocal scaling. -/
instance scaled_backtracking_penalty_isBregmanPotentialOn
    (g ω : E → EReal) [IsProperExtendedRealFunction g]
    [IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)] (Lk : PosReal) :
    IsBregmanPotentialOn ω
      (effective_domain ((((1 / Lk : PosReal) : EReal) • g))) (1 : ℝ) := by
  let hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ) := inferInstance
  refine
    { toIsProperExtendedRealFunction := hω.toIsProperExtendedRealFunction
      closed := hω.closed
      convex := hω.convex
      differentiableOn_subdifferential_domain := hω.differentiableOn_subdifferential_domain
      subset_effective_domain := ?_
      sigma_pos := hω.sigma_pos
      strongConvexOn := ?_ }
  · rw [scaled_backtracking_penalty_effective_domain_eq g Lk]
    exact hω.subset_effective_domain
  · rw [scaled_backtracking_penalty_effective_domain_eq g Lk]
    exact hω.strongConvexOn

/-- For a Bregman potential, adding the indicator of `C` has effective domain `C`. -/
theorem IsBregmanPotentialOn.effectiveDomain_add_indicator
    {ω : E → EReal} {C : Set E} {σ : ℝ} (hω : IsBregmanPotentialOn ω C σ) :
    effective_domain (ω + δ_ C) = C := by
  ext x
  constructor
  · intro hx
    by_cases hxC : x ∈ C
    · exact hxC
    · have hx_top : (ω + δ_ C) x = ⊤ := by
        simpa [Pi.add_apply, extendedIndicator_of_not_mem hxC] using
          EReal.add_top_of_ne_bot (hω.toIsProperExtendedRealFunction.ne_bot x)
      exact False.elim ((ne_of_lt (mem_effective_domain.mp hx)) hx_top)
  · intro hxC
    have hxω : x ∈ effective_domain ω := hω.subset_effective_domain hxC
    simpa [Pi.add_apply, extendedIndicator_of_mem hxC] using hxω

/-- Adding the indicator of the feasible set to a Bregman potential gives a proper function
whenever a feasible point `x` is available. -/
theorem IsBregmanPotentialOn.add_indicator_proper_of_mem
    {ω : E → EReal} {C : Set E} {σ : ℝ}
    (hω : IsBregmanPotentialOn ω C σ) {x : E} (hx : x ∈ C) :
    IsProperExtendedRealFunction (ω + δ_ C) :=
  ⟨add_extendedIndicator_apply_ne_bot ω C hω.toIsProperExtendedRealFunction.ne_bot,
    ⟨x, hω.effectiveDomain_add_indicator.symm ▸ hx⟩⟩

/-- Restricting a Bregman potential `ω` to a closed feasible set `C` by adding its extended
indicator gives a proper, lower semicontinuous, convex function when `xk` lies in `C` and in
the subdifferential domain of `ω`. -/
theorem IsBregmanPotentialOn.add_indicator_properClosedConvex
    {ω : E → EReal} {C : Set E} {σ : ℝ} {xk : E}
    (hC_closed : IsClosed C)
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    IsProperExtendedRealFunction (ω + δ_ C) ∧
      LowerSemicontinuous (ω + δ_ C) ∧
      is_convex_function (ω + δ_ C) := by
  have hindicator_ne_bot (x : E) : (δ_ C) x ≠ ⊥ := by
    by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
  refine ⟨hω.add_indicator_proper_of_mem hxk.1, ?_, ?_⟩
  · refine hω.closed.add' hC_closed.lowerSemicontinuous_extendedIndicator ?_
    intro x
    exact EReal.continuousAt_add
      (Or.inr (hindicator_ne_bot x)) (Or.inl (hω.toIsProperExtendedRealFunction.ne_bot x))
  · exact is_convex_function_pointwise_add hω.convex
      (extendedIndicator_isConvexFunction_of_convex C hω.strongConvexOn.1)
      hω.toIsProperExtendedRealFunction.ne_bot hindicator_ne_bot

/-- A Bregman potential remains strongly convex after adding the indicator of its feasible set. -/
theorem IsBregmanPotentialOn.strongConvexOn_add_indicator
    {ω : E → EReal} {C : Set E} {σ : ℝ} (hω : IsBregmanPotentialOn ω C σ) :
    StrongConvexOn (effective_domain (ω + δ_ C)) σ
      (fun x ↦ ((ω + δ_ C) x).toReal) := by
  rw [StrongConvexOn, UniformConvexOn]
  refine ⟨?_, ?_⟩
  · rw [hω.effectiveDomain_add_indicator]
    exact hω.strongConvexOn.1
  · intro x hx y hy a b ha hb hab
    have hxC : x ∈ C := by rwa [hω.effectiveDomain_add_indicator] at hx
    have hyC : y ∈ C := by rwa [hω.effectiveDomain_add_indicator] at hy
    have hzC : a • x + b • y ∈ C := hω.strongConvexOn.1 hxC hyC ha hb hab
    rw [toReal_addIndicator_eq_of_mem hzC, toReal_addIndicator_eq_of_mem hxC,
      toReal_addIndicator_eq_of_mem hyC]
    exact hω.strongConvexOn.2 hxC hyC ha hb hab

end


section RealBregmanConvexity
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strict convexity and differentiability at the second point make the real Bregman distance positive for distinct domain points. -/
lemma bregmanDistance_pos_of_ne_of_strictConvexOn
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) (hxy : x ≠ y) :
    0 < B[ω] x y := by
  let φ : ℝ → ℝ := fun t ↦ ω (AffineMap.lineMap y x t)
  have hφ_strict :
      StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    strictConvexOnSegmentLineMap ω D hω hx hy hxy
  have hφ_deriv : HasDerivAt φ (inner ℝ (∇ ω y) (x - y)) 0 :=
    lineMapDerivAtZero_eq_innerGradient ω hy_diff
  -- Compare the derivative at the left endpoint with the secant slope on `[0, 1]`.
  have hφ_slope :
      deriv φ 0 < slope φ 0 1 := by
    exact hφ_strict.deriv_lt_slope (by simp) (by simp) (show (0 : ℝ) < 1 by norm_num)
      hφ_deriv.differentiableAt
  rw [hφ_deriv.deriv] at hφ_slope
  have hsupport : inner ℝ (∇ ω y) (x - y) < ω x - ω y := by
    -- Evaluate the secant slope using the segment endpoints `0` and `1`.
    simpa [φ, slope_def_field, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      one_smul, zero_smul] using hφ_slope
  -- Rearranging the strict lower support inequality is exactly the Bregman formula.
  rw [bregmanDistance_apply_real]
  linarith

-- Proof sketch: use the first-order lower support inequality for the convex function `ω` at `y`;
-- `StrictConvexOn` is only used through its canonical `ConvexOn` companion.
/-- Convexity and differentiability at the second point imply nonnegativity of the real Bregman distance. -/
theorem bregmanDistance_nonneg_of_convexOn
    (ω : E → ℝ) (D : Set E) (hω : ConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    0 ≤ B[ω] x y := by
  let φ : ℝ → ℝ := fun t ↦ ω (AffineMap.lineMap y x t)
  have hφ_convex_pre :
      ConvexOn ℝ ((AffineMap.lineMap y x) ⁻¹' D) φ := by
    convert! (hω.comp_affineMap (AffineMap.lineMap y x)) using 1 <;> simp [φ]
  have hφ_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine hφ_convex_pre.subset ?_ (convex_Icc 0 1)
    intro t ht
    exact hω.1.lineMap_mem hy hx ht
  have hφ_deriv : HasDerivAt φ (inner ℝ (∇ ω y) (x - y)) 0 :=
    lineMapDerivAtZero_eq_innerGradient ω hy_diff
  -- Compare the derivative at `0` with the secant slope from `0` to `1`.
  have hφ_slope :
      deriv φ 0 ≤ slope φ 0 1 := by
    exact hφ_convex.deriv_le_slope (by simp) (by simp) (show (0 : ℝ) < 1 by norm_num)
      hφ_deriv.differentiableAt
  rw [hφ_deriv.deriv] at hφ_slope
  have hsupport : inner ℝ (∇ ω y) (x - y) ≤ ω x - ω y := by
    -- Evaluate the secant slope between the segment endpoints.
    simpa [φ, slope_def_field, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
      one_smul, zero_smul] using hφ_slope
  -- Rearranging the support inequality gives the Bregman nonnegativity claim.
  rw [bregmanDistance_apply_real]
  linarith

-- Proof sketch: apply the first-order lower support inequality for a differentiable convex
-- function at `y` to obtain `0 ≤ B[ω] x y`. If `x ≠ y`, strict convexity upgrades that support
-- inequality to a strict inequality, so `B[ω] x y > 0`. Combining this strict positivity with
-- the canonical diagonal identity `bregmanDistance_self_eq_zero` gives the equality
-- characterization. For this fixed pair `(x, y)`, only differentiability at the second argument
-- `y` is used.
/-- For a strictly convex function differentiable at the second point, the real Bregman distance vanishes exactly when the points coincide. -/
theorem bregmanDistance_eq_zero_iff_eq_of_strictConvexOn
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    B[ω] x y = 0 ↔ x = y := by
  constructor
  · intro hB
    -- Off the diagonal, strict convexity upgrades nonnegativity to strict positivity.
    by_contra hxy
    have hpos : 0 < B[ω] x y :=
      bregmanDistance_pos_of_ne_of_strictConvexOn ω D hω hx hy hy_diff hxy
    linarith
  · intro hxy
    -- The diagonal case is the canonical Bregman identity from Definition 9.2.
    simpa using (bregmanDistance_eq_zero_of_eq (ω := Function.toEReal ω) hxy)

/-- Strict convexity gives both nonnegativity and the diagonal equality characterization for the real Bregman distance. -/
theorem bregmanDistance_nonneg_and_eq_zero_iff
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    0 ≤ B[ω] x y ∧ (B[ω] x y = 0 ↔ x = y) := by
  exact ⟨bregmanDistance_nonneg_of_convexOn ω D hω.convexOn hx hy hy_diff,
    bregmanDistance_eq_zero_iff_eq_of_strictConvexOn ω D hω hx hy hy_diff⟩

end RealBregmanConvexity

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The additive three-point Bregman identity with base point `x`, intermediate point `a`,
and comparison point `u`. -/
lemma mirrorDescentThreePointAddForm
    (ω : E → EReal) (x a u : E) :
    inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) x) - (∇ (fun z ↦ (ω z).toReal) a))
        (u - a) +
      B[ω] u x =
    B[ω] u a + B[ω] a x := by
  exact bregmanDistance_three_point_add ω u a x

/-- Subtracting Bregman distances with common base point `x0` leaves a potential difference
and the gradient pairing with the displacement `u - y`. -/
lemma bregmanDifference_sub_sameBase
    (ω : E → EReal) (u y x0 : E) :
    B[ω] u x0 - B[ω] y x0 =
      (ω u).toReal - (ω y).toReal -
        inner ℝ (∇ (fun z ↦ (ω z).toReal) x0) (u - y) := by
  -- Expand both Bregman terms at the common base `x0`; the shared base contribution cancels.
  let grad := ∇ (fun z ↦ (ω z).toReal) x0
  calc
    B[ω] u x0 - B[ω] y x0 =
        (ω u).toReal - (ω y).toReal -
          (inner ℝ grad (u - x0) - inner ℝ grad (y - x0)) := by
      rw [bregmanDistance_def, bregmanDistance_def]
      dsimp [grad]
      ring
    _ =
        (ω u).toReal - (ω y).toReal -
          inner ℝ grad (u - y) := by
      congr 1
      calc
        inner ℝ grad (u - x0) - inner ℝ grad (y - x0)
            = (inner ℝ grad u - inner ℝ grad x0) - (inner ℝ grad y - inner ℝ grad x0) := by
                rw [inner_sub_right, inner_sub_right]
        _ = inner ℝ grad u - inner ℝ grad y := by ring
        _ = inner ℝ grad (u - y) := by
              rw [inner_sub_right]

/-- The three-point Bregman difference equals the negative gradient-gap pairing with
the displacement from the intermediate point `a` to the comparison point `u`. -/
lemma mirrorDescent_targetDrop_eq_neg_threePointPairing
    (ω : E → EReal) (x a u : E) :
    B[ω] u x - B[ω] u a - B[ω] a x =
      -inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) x) - (∇ (fun z ↦ (ω z).toReal) a))
        (u - a) := by
  -- Repackage the add-form three-point identity into the exact subtraction surface used below.
  have hadd :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) x) - (∇ (fun z ↦ (ω z).toReal) a))
          (u - a) +
        B[ω] u x =
      B[ω] u a + B[ω] a x :=
    mirrorDescentThreePointAddForm ω x a u
  linarith

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ω : E → EReal} {C : Set E} {σ : ℝ}

/-- At a feasible point of a Bregman potential, every subgradient of its lifted real part is
a subgradient of the original extended-real potential. -/
lemma mem_subdifferential_of_mem_subdifferential_toReal
    (hω : IsBregmanPotentialOn ω C σ)
    {y : E} (hyC : y ∈ C) {s : Module.Dual ℝ E}
    (hs : s ∈ subdifferential (Function.toEReal (fun z ↦ (ω z).toReal)) y) :
    s ∈ subdifferential ω y := by
  exact mem_subdifferential_of_mem_subdifferential_toReal_of_isProper
    hω.toIsProperExtendedRealFunction (hω.subset_effective_domain hyC) hs

end
