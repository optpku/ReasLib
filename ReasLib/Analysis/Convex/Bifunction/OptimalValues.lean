/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Pairing

/-!
# Primal and dual optimal values of bifunctions

The infimum of a primal section and the supremum of an adjoint section are
the negatives of the corresponding conjugate pairings at zero. Translating and
tilting the bifunction gives formulas for the tilted primal and dual values at
arbitrary parameter and dual coordinates. Equality of those values is
equivalent to equality of the Fenchel and adjoint pairings.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

/-- The supremum of an adjoint section is minus its adjoint pairing at the
primal origin. -/
theorem sSup_adjointCoord_eq_neg_pairing_zero
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) :
    sSup (Set.range (adjointCoord F xStar)) = -adjointPairingCoord F 0 xStar := by
  rw [sSup_range, adjointPairingCoord_eq_concaveConjugate,
    ERealConvex.concaveConjugate_zero, neg_neg]

/-- The primal infimum and adjoint supremum at the relevant origins are the
negatives of their pairings. At the two origins the optimal values coincide
exactly when the pairings coincide. -/
theorem optimalValuesAtZero (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (∀ u, sInf (Set.range (F u)) = -ERealConvex.fenchelConjugate (F u) 0) ∧
      (∀ xStar, sSup (Set.range (adjointCoord F xStar)) = -adjointPairingCoord F 0 xStar) ∧
        (sInf (Set.range (F 0)) = sSup (Set.range (adjointCoord F 0)) ↔
          ERealConvex.fenchelConjugate (F 0) 0 = adjointPairingCoord F 0 0) := by
  have hPrimal (u : Fin m → ℝ) :
      sInf (Set.range (F u)) = -ERealConvex.fenchelConjugate (F u) 0 := by
    rw [sInf_range, fenchelConjugate_zero_eq_neg_iInf, neg_neg]
  have hDual := sSup_adjointCoord_eq_neg_pairing_zero F
  refine ⟨hPrimal, hDual, ?_⟩
  rw [hPrimal 0, hDual 0]
  exact ⟨fun h => by simpa only [neg_neg] using congrArg Neg.neg h, congrArg Neg.neg⟩

/-- The range of the translated adjoint at zero is the range of the
parameter-tilted adjoint objective. -/
theorem range_adjointCoord_translateTilt_zero
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    Set.range (fun vStar => adjointCoord (translatedTiltedBifunction F u xStar) 0 vStar) =
      Set.range (fun vStar => adjointCoord F xStar vStar - ↑(u ⬝ᵥ vStar)) :=
  congrArg Set.range (funext (adjointCoord_translateTilt_zero (F := F) u xStar))

private theorem sInf_tiltedPrimal_eq_translateTilt_zero
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    sInf (Set.range (fun y => F u y - ↑(y ⬝ᵥ xStar))) =
      sInf (Set.range (translatedTiltedBifunction F u xStar 0)) :=
  congrArg (fun g : (Fin n → ℝ) → EReal => sInf (Set.range g))
    (translateTilt_zero F u ((dotProductBilin ℝ ℝ).flip xStar)).symm

/-- The primal infimum at zero after translation and tilting is minus the
Fenchel pairing at the prescribed parameter and tilt. -/
theorem sInf_translateTilt_zero_eq_neg_pairing
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    sInf (Set.range (translatedTiltedBifunction F u xStar 0)) =
      -ERealConvex.fenchelConjugate (F u) xStar := by
  rw [← sInf_tiltedPrimal_eq_translateTilt_zero, sInf_range,
    ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg]

/-- The adjoint supremum at zero after translation and tilting is minus the
original adjoint pairing at the prescribed coordinates. -/
theorem sSup_adjointCoord_translateTilt_zero_eq_neg_pairing
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    sSup (Set.range (fun vStar => adjointCoord (translatedTiltedBifunction F u xStar) 0 vStar)) =
      -adjointPairingCoord F u xStar := by
  rw [sSup_adjointCoord_eq_neg_pairing_zero, adjointPairingCoord_translateTilt_zero]

private theorem sSup_tiltedDual_eq_adjointCoord_translateTilt_zero
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    sSup (Set.range (fun vStar => adjointCoord F xStar vStar - ↑(u ⬝ᵥ vStar))) =
      sSup (Set.range (fun vStar => adjointCoord (translatedTiltedBifunction F u xStar) 0 vStar)) :=
  congrArg sSup (range_adjointCoord_translateTilt_zero (F := F) u xStar).symm

/-- The tilted primal infimum and dual supremum equal the negatives of the
Fenchel pairing and adjoint pairing, respectively. -/
theorem tiltedOptimalValues (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    sInf (Set.range (fun y => F u y - ↑(y ⬝ᵥ xStar))) = -ERealConvex.fenchelConjugate (F u) xStar ∧
      sSup (Set.range (fun vStar => adjointCoord F xStar vStar - ↑(u ⬝ᵥ vStar))) =
        -adjointPairingCoord F u xStar :=
  ⟨(sInf_tiltedPrimal_eq_translateTilt_zero u xStar).trans
      (sInf_translateTilt_zero_eq_neg_pairing u xStar),
    (sSup_tiltedDual_eq_adjointCoord_translateTilt_zero u xStar).trans
      (sSup_adjointCoord_translateTilt_zero_eq_neg_pairing u xStar)⟩

end Bifunction

/-- The translated and tilted primal and dual programs have equal
extended-real optimal values. -/
def HasEqualOptimalValuesForTranslatedTiltedPrograms {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ) : Prop :=
  sInf (Set.range (fun y => F u y - ↑(y ⬝ᵥ xStar))) =
    sSup (Set.range (fun vStar => Bifunction.adjointCoord F xStar vStar - ↑(u ⬝ᵥ vStar)))

/-- The Fenchel pairing and adjoint pairing agree exactly when the translated
and tilted primal and dual programs have equal optimal values. -/
theorem Bifunction.pairing_eq_iff_equalTiltedValues {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (F u) xStar = adjointPairingCoord F u xStar ↔
      HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar := by
  unfold HasEqualOptimalValuesForTranslatedTiltedPrograms
  obtain ⟨hPrimal, hDual⟩ := tiltedOptimalValues F u xStar
  rw [hPrimal, hDual]
  exact ⟨congrArg Neg.neg, fun h => by simpa only [neg_neg] using congrArg Neg.neg h⟩
