/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Approximate
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
# Linear minorants from subgradients at the origin

For a function on a real coordinate space that vanishes at the origin, a subgradient
there gives a linear minorant. An approximate subgradient of a convex function gives
an affine minorant with intercept minus the approximation tolerance. A fixed slope
valid at every positive tolerance gives an exact linear minorant. Such a minorant
exists for a proper convex function when the origin lies in the relative interior of
its effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 27.
-/

public section

namespace ERealFunction

/-- A subgradient of a perturbation function at the origin gives a
zero-intercept linear minorant once the function vanishes at the origin. -/
theorem linearMinorant_of_subgradientAt_zero
    {n : ℕ} {Γ : (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ}
    (hΓ0 : Γ (0 : Fin n → ℝ) = 0)
    (hSub : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet Γ 0) :
    ∀ z : Fin n → ℝ, ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ Γ z := by
  intro z
  -- Specialize the subgradient inequality at `0` and use `Γ 0 = 0` to remove the intercept.
  have hz :
      Γ 0 + ((((dotProductEquiv ℝ (Fin n) xStar) (z - 0) : ℝ) : EReal)) ≤ Γ z :=
    hSub z
  simpa [hΓ0, dotProductEquiv_apply_apply, dotProduct_comm] using hz

/-- An `ε`-subgradient at the origin gives an affine minorant whose
intercept is exactly `-ε`. -/
theorem affineMinorant_of_approximateSubgradientAt_zero
    {n : ℕ} {Γ : (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ} {ε : NNReal}
    (hΓconv : ConvexFunction Γ)
    (hΓ0 : Γ (0 : Fin n → ℝ) = 0)
    (hApprox : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt Γ 0 ε) :
    ∀ z : Fin n → ℝ, (((z ⬝ᵥ xStar - ε : ℝ) : EReal) ≤ Γ z) := by
  have hΓ0finite : Γ (0 : Fin n → ℝ) ≠ (⊤ : EReal) ∧ Γ (0 : Fin n → ℝ) ≠ (⊥ : EReal) := by
    constructor <;> simpa [hΓ0]
  -- Rewrite the approximate-subgradient membership as the translated affine-minorant inequality.
  have hMinorant :
      ∀ y : Fin n → ℝ,
        (((dotProduct y xStar - ε : ℝ) : EReal) ≤ translatedDifferenceFunctionAt Γ 0 y) := by
    exact
      (mem_approximateSubdifferential_iff_affine_minorant
        (f := Γ) hΓconv 0 hΓ0finite ε xStar).1 hApprox
  intro z
  -- At the origin, the translated-difference function is just `Γ` itself.
  simpa [translatedDifferenceFunctionAt, hΓ0, dotProduct_comm] using hMinorant z

/-- If one vector belongs to every positive approximate
subdifferential of `Γ` at the origin, then it is an actual subgradient there and therefore gives
the desired supporting linear minorant. -/
theorem linearMinorant_of_all_approximateSubgradientsAt_zero
    {n : ℕ} {Γ : (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ}
    (hΓconv : ConvexFunction Γ)
    (hΓ0 : Γ (0 : Fin n → ℝ) = 0)
    (hApprox :
      ∀ ε : {ε : NNReal // 0 < ε},
        dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt Γ 0 ε.1) :
    ∀ z : Fin n → ℝ, ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ Γ z := by
  have hΓ0finite : Γ (0 : Fin n → ℝ) ≠ (⊤ : EReal) ∧ Γ (0 : Fin n → ℝ) ≠ (⊥ : EReal) := by
    constructor <;> simpa [hΓ0]
  have hApproxTheory :=
    approximateSubdifferential_conjugate_le_and_properties
      Γ hΓconv 0 hΓ0finite
  have hMemInter :
      dotProductEquiv ℝ (Fin n) xStar ∈
        ⋂ ε : {ε : NNReal // 0 < ε}, approximateSubdifferentialAt Γ 0 ε.1 := by
    -- Package the uniform approximate-subgradient hypothesis as membership in the canonical
    -- positive-`ε` intersection.
    exact Set.mem_iInter.2 hApprox
  have hSub :
      dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet Γ 0 := by
    -- Proposition 23.6.1 identifies that intersection with the exact subdifferential.
    rw [← hApproxTheory.2.2.2.2.2]
    exact hMemInter
  exact linearMinorant_of_subgradientAt_zero hΓ0 hSub

/-- Once the zero-balance slice gap is known to be proper convex with
`0` in the relative interior of its effective domain, Theorem 23.4 supplies a subgradient at the
origin, and that subgradient is exactly the desired supporting linear minorant. -/
theorem exists_linearMinorant_of_zero_mem_ri_domain
    {n : ℕ} {Γ : (Fin n → ℝ) → EReal}
    (hΓproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) Γ)
    (h0ri :
      (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n
        (_root_.effectiveDomain (Set.univ : Set (Fin n → ℝ)) Γ))
    (hΓ0 : Γ (0 : Fin n → ℝ) = 0) :
    ∃ xStar : Fin n → ℝ,
      ∀ z : Fin n → ℝ, ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ Γ z := by
  have hSubNonempty : Set.Nonempty (subgradientInequalitySet Γ 0) := by
    -- Theorem 23.4 turns the relative-interior hypothesis into subdifferentiability at `0`.
    have hz : (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ (effective_domain Γ) := by
      simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
        effectiveDomain_univ_eq_effective_domain] using h0ri
    rw [subgradientInequalitySet_eq_subdifferential (intrinsicInterior_subset hz)]
    exact subdifferential_nonempty_at_relativeInterior_point Γ 0
      ((convexFunctionOn_univ_iff_is_convex_function Γ).mp hΓproper.1) hz
  rcases hSubNonempty with ⟨xStarDual, hSub⟩
  let xStar : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xStarDual
  refine ⟨xStar, ?_⟩
  -- Rewrite the dual witness in Euclidean coordinates and invoke the zero-subgradient helper.
  have hSubVec : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet Γ 0 := by
    simpa [xStar] using hSub
  exact linearMinorant_of_subgradientAt_zero hΓ0 hSubVec

end ERealFunction
