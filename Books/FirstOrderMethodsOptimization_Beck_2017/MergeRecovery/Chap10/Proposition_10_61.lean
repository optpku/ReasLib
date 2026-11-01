import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_64
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Proposition_10_61
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_17
import ReasLib.MergeRecovery.PrivateAccess

local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp (ofLp toLp)
open scoped BigOperators

section

variable {n : ℕ}

local notation "E₂" => EuclideanSpace ℝ (Fin n)
local notation "E" => WithLp (⊤ : ENNReal) (Fin n → ℝ)
local notation "E*" => WithLp (1 : ENNReal) (Fin n → ℝ)
local notation "coordToLinf" => (fun z : E₂ ↦ toLp (⊤ : ENNReal) (ofLp z))

/- Proposition 10.61 is a `bridge/view` item in the chapter's non-Euclidean duality API. The
Chapter 10 source-facing owner is `Λ[a]` from Lemma 10.61 / Definition 10.64. Domain sampling in
the surrounding `ℓ∞/ℓ¹` pair identifies:
- `lpPairingDual` and `lpPairingDual_apply` from Proposition 1.9 as the canonical owner for the
  coordinate functional represented by an `ℓ¹` vector on `WithLp (⊤ : ENNReal)`;
- `LinearMap.toContinuousLinearMap` as the canonical bridge from that finite-dimensional linear
  functional to the continuous-dual owner used by `Λ[·]`;
- `innerProductSubdifferentialAt` as the Chapter 3 owner on the Euclidean coordinate model, with
  `subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints` and
  `l1CoordinateSubgradientVectors` giving its coordinatewise `ℓ¹` sign-cube companion;
- `primalCounterparts_eq_preimage_subdifferentialAt_norm` from Definition 10.64 as the chapter
  bridge from `Λ[·]` to the canonical subdifferential owner.

The primitive data are only the coefficient vector `a : E*`, so the public statement should stay
on `Λ[LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp a))]` rather than
introducing a second local name for the same functional. The Euclidean point `toLp 2 (ofLp a)` and
the coordinate transport `coordToLinf` are derived bridge data. The first theorem therefore uses
the Chapter 3 owner `innerProductSubdifferentialAt`, and the coordinatewise sign-cube description is
kept as a companion theorem. -/

-- Proof sketch: use `primalCounterparts_eq_preimage_subdifferentialAt_norm` to identify
-- `Λ[LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp a))]` with the
-- subdifferential of the `ℓ¹` norm in the `ℓ∞/ℓ¹` dual pair, then transport that owner set along
-- the canonical `WithLp` equivalence between the Euclidean coordinate model `E₂` and the primal
-- `ℓ∞` model `E`.
/- Helper for Proposition 10.61: a point of the `ℓ∞` unit ball has all coordinates in
`[-1, 1]`. -/
theorem source0_primalCounterparts_lpPairingDual_top_eq_image_euclideanSubdifferentialAt_l1
    (a : E*) :
    Λ[LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp a))] =
      coordToLinf ''
        innerProductSubdifferentialAt (fun y : E₂ ↦ ‖toLp 1 (ofLp y)‖) (toLp 2 (ofLp a)) := by
  ext z
  -- Compare both sides through the same coordinatewise sign constraints.
  calc
    z ∈ Λ[LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp a))] ↔
        (∀ i, a i ≠ 0 → z i = Real.sign (a i)) ∧
          ∀ i, a i = 0 → |z i| ≤ 1 :=
      mem_primalCounterparts_lpPairingDual_top_iff a
    _ ↔ toLp 2 (ofLp z) ∈
        innerProductSubdifferentialAt (fun y : E₂ ↦ ‖toLp 1 (ofLp y)‖) (toLp 2 (ofLp a)) := by
          simpa using
            (source0_mem_euclideanSubdifferentialAt_l1_norm_iff
              (x := toLp 2 (ofLp a)) (z := toLp 2 (ofLp z))).symm
    _ ↔ z ∈
        coordToLinf ''
          innerProductSubdifferentialAt (fun y : E₂ ↦ ‖toLp 1 (ofLp y)‖) (toLp 2 (ofLp a)) :=
      (mem_image_coordToLinf_iff
        (innerProductSubdifferentialAt (fun y : E₂ ↦ ‖toLp 1 (ofLp y)‖) (toLp 2 (ofLp a)))).symm

-- Proof sketch: combine the transported-owner theorem above with
-- `subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints`. Under the `coordToLinf`
-- transport, Euclidean coordinates are exactly the original `Fin n → ℝ` coordinates, so the
-- right-hand side becomes the familiar coordinatewise sign-cube formula.
/- Proposition 10.61: after unpacking the transported Chapter 3 owner
`innerProductSubdifferentialAt`, the source set `Λ_a` is the coordinatewise sign cube
`{z : ℝ^n | z_i = sgn(a_i)` on the nonzero coordinates of `a`, and `|z_j| ≤ 1` on the zero
coordinates}. In the textbook nonzero case, this is the usual description of
`∂ h(a)` for `h(x) = ‖x‖₁`. -/
end
