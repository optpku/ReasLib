/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Adjoint
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.Conjugate.Concave

/-!
# Coordinate adjoints and pairings

Dot products identify the dual coordinates used in the bifunction adjoint.
The adjoint pairing is the concave conjugate of an adjoint section in the
parameter coordinate. Starting from the sectionwise Fenchel pairing, one
concave conjugation gives the coordinate adjoint and a second gives the
adjoint pairing. The module also gives the translation and tilt identities
and defines the inner-product equation as equality of the two pairings.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

/-- The bifunction adjoint evaluated on the dot-product functionals of the two
dual coordinate vectors. -/
noncomputable def adjointCoord (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) : EReal :=
  adjoint F ((dotProductBilin ℝ ℝ).flip xStar) ((dotProductBilin ℝ ℝ).flip uStar)

/-- The adjoint pairing is the infimum of the parameter dot product minus the
adjoint section value. -/
noncomputable def adjointPairingCoord (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) : EReal :=
  sInf (Set.range fun uStar : Fin m → ℝ => ↑(u ⬝ᵥ uStar) - adjointCoord F xStar uStar)

/-- The adjoint pairing is the concave conjugate of the adjoint section at `xStar`. -/
theorem adjointPairingCoord_eq_concaveConjugate
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    adjointPairingCoord F u xStar = ERealConvex.concaveConjugate (adjointCoord F xStar) u := by
  unfold adjointPairingCoord ERealConvex.concaveConjugate ERealFunction.concaveConjugate
  simp only [sInf_range]
  apply iInf_congr
  intro uStar
  change ↑(u ⬝ᵥ uStar) - adjointCoord F xStar uStar =
    ↑(uStar ⬝ᵥ u) + -adjointCoord F xStar uStar
  rw [sub_eq_add_neg, dotProduct_comm u uStar]

/-- Tilting translates the dual coordinate of the adjoint. Translating the
primal parameter subtracts its pairing with the parameter dual vector. -/
theorem adjointCoord_translateTilt {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u vStar : Fin m → ℝ} {xStar yStar : Fin n → ℝ} :
    adjointCoord (translatedTiltedBifunction F u xStar) yStar vStar =
      adjointCoord F (xStar + yStar) vStar - ↑(u ⬝ᵥ vStar) := by
  have hEval : ((dotProductBilin ℝ ℝ).flip vStar) u = u ⬝ᵥ vStar := rfl
  simpa only [adjointCoord, translatedTiltedBifunction, map_add, hEval] using
    (adjoint_translateTilt F u ((dotProductBilin ℝ ℝ).flip xStar)
      ((dotProductBilin ℝ ℝ).flip yStar) ((dotProductBilin ℝ ℝ).flip vStar))

/-- At zero in the objective dual coordinate, the translated adjoint section
is the original adjoint section minus the parameter tilt. -/
theorem adjointCoord_translateTilt_zero {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) (vStar : Fin m → ℝ) :
    adjointCoord (translatedTiltedBifunction F u xStar) 0 vStar =
      adjointCoord F xStar vStar - ↑(u ⬝ᵥ vStar) := by
  simpa only [add_zero] using
    (adjointCoord_translateTilt (F := F) (u := u) (vStar := vStar) (xStar := xStar)
      (yStar := 0))

/-- At the primal origin, the adjoint pairing of a translated and tilted bifunction
is the original adjoint pairing at the translation parameter and the shifted dual coordinate. -/
theorem adjointPairingCoord_translateTilt_primalZero
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (xStar yStar : Fin n → ℝ) :
    adjointPairingCoord (translatedTiltedBifunction F u xStar) 0 yStar =
      adjointPairingCoord F u (xStar + yStar) := by
  simp only [adjointPairingCoord, sInf_range]
  apply iInf_congr
  intro vStar
  rw [adjointCoord_translateTilt]
  have hNegSub :
      -(adjointCoord F (xStar + yStar) vStar - ↑(u ⬝ᵥ vStar)) =
        -adjointCoord F (xStar + yStar) vStar + ↑(u ⬝ᵥ vStar) :=
    EReal.neg_sub (Or.inr (by simp)) (Or.inr (by simp))
  rw [zero_dotProduct, EReal.coe_zero, zero_sub, hNegSub, sub_eq_add_neg, add_comm]

/-- The adjoint pairing of the translated and tilted bifunction at the two
origins is the original adjoint pairing at `u` and `xStar`. -/
theorem adjointPairingCoord_translateTilt_zero {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    adjointPairingCoord (translatedTiltedBifunction F u xStar) 0 0 =
      adjointPairingCoord F u xStar := by
  simpa only [add_zero] using adjointPairingCoord_translateTilt_primalZero (F := F) u xStar 0

/-- The coordinate adjoint is the concave conjugate, in the parameter, of the
sectionwise Fenchel pairing at `xStar`. -/
theorem adjointCoord_eq_concaveConjugate_pairing
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    adjointCoord F xStar uStar =
      ERealConvex.concaveConjugate (fun u => ERealConvex.fenchelConjugate (F u) xStar) uStar := by
  change (⨅ z : (Fin m → ℝ) × (Fin n → ℝ),
      F z.1 z.2 - ↑(z.2 ⬝ᵥ xStar) + ↑(z.1 ⬝ᵥ uStar)) =
    sInf (Set.range fun u : Fin m → ℝ =>
      ↑(u ⬝ᵥ uStar) + -ERealConvex.fenchelConjugate (F u) xStar)
  rw [← iInf_prod' (fun (u : Fin m → ℝ) (x : Fin n → ℝ) =>
    F u x - ↑(x ⬝ᵥ xStar) + ↑(u ⬝ᵥ uStar)), sInf_range]
  apply iInf_congr
  intro u
  rw [← iInf_add_real_eq, ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg, add_comm]

/-- The adjoint pairing applies the concave conjugate twice in the parameter
to the sectionwise Fenchel pairing at `xStar`. -/
theorem adjointPairingCoord_eq_iteratedConjugate
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    adjointPairingCoord F u xStar =
      ERealConvex.concaveConjugate
        (ERealConvex.concaveConjugate (fun v => ERealConvex.fenchelConjugate (F v) xStar)) u := by
  rw [adjointPairingCoord_eq_concaveConjugate]
  exact congrArg (fun g => ERealConvex.concaveConjugate g u)
    (funext (adjointCoord_eq_concaveConjugate_pairing (F := F) xStar))

/-- If the adjoint section at `xStar` is constantly bottom, its pairing with
every primal parameter is top. -/
theorem adjointPairingCoord_eq_top_of_adjoint_eq_bot
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {xStar : Fin n → ℝ}
    (hAllBot : ∀ uStar, adjointCoord F xStar uStar = ⊥) :
    ∀ u, adjointPairingCoord F u xStar = ⊤ := by
  intro u
  rw [adjointPairingCoord, sInf_range]
  apply le_antisymm le_top
  exact le_iInf fun uStar => by simp [hAllBot uStar]

end Bifunction

/-- The inner-product equation holds when the sectionwise Fenchel pairing
agrees with the adjoint pairing at every pair of coordinates. -/
def HasInnerProductEquation {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ∀ u xStar, ERealConvex.fenchelConjugate (F u) xStar =
    Bifunction.adjointPairingCoord F u xStar

/-- The kernel obtained by taking the Fenchel conjugate of each decision section of `F`. -/
noncomputable abbrev convexBifunctionClosedKernel {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u => ERealConvex.fenchelConjugate (F u)

namespace Bifunction

variable {m n : ℕ}

/-- At `v`, take the convex conjugate in the parameter of the sectionwise Fenchel pairing. -/
noncomputable def convexConjugateOfParameterPairing
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → (Fin m → ℝ) → EReal :=
  fun v => ERealConvex.fenchelConjugate (fun w => convexBifunctionClosedKernel F w v)

/-- Take the Fenchel pairing of the convex parameter conjugate, with the parameter
coordinate first in the result. -/
noncomputable def iteratedConvexPairing
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u v => ERealConvex.fenchelConjugate (convexConjugateOfParameterPairing F v) u

end Bifunction
