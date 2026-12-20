/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SignedInverseAdjoint
public import ReasLib.Analysis.Convex.Function.LinearPreimage
import ReasLib.Analysis.Convex.Bifunction.Biadjoint
import ReasLib.LinearAlgebra.FinAppend

/-!
# Biconjugacy for signed inverse adjoints

Applying the signed inverse adjoint twice recovers a coordinate bifunction that is
jointly lower semicontinuous, proper, and convex. The result uses Fenchel biconjugacy
on the concatenated coordinates. Negating the first block is an involution preserving
the dot product, so the two sign changes cancel in the double adjoint.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- Negate the first block of a packed `(u,x)` vector. -/
private noncomputable def signFirstBlock {m n : Nat} (z : Fin (m + n) → ℝ) : Fin (m + n) → ℝ :=
  Fin.append (fun i ↦ -z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd m j))

private lemma signFirstBlock_involutive {m n : Nat} (z : Fin (m + n) → ℝ) :
    signFirstBlock (signFirstBlock z) = z := by
  ext i
  cases i using Fin.addCases <;> simp [signFirstBlock]

private lemma dotProduct_signFirstBlock {m n : Nat} (z w : Fin (m + n) → ℝ) :
    dotProduct (signFirstBlock z) (signFirstBlock w) = dotProduct z w := by
  simp [dotProduct, Fin.sum_univ_add, signFirstBlock]

private lemma conjugate_precomp_signFirstBlock {m n : Nat}
    (g : (Fin (m + n) → ℝ) → EReal) (y : Fin (m + n) → ℝ) :
    ERealConvex.fenchelConjugate (fun z ↦ g (signFirstBlock z)) (signFirstBlock y) =
      ERealConvex.fenchelConjugate g y := by
  simp only [fenchelConjugate_eq_iSup]
  apply le_antisymm
  · refine iSup_le ?_
    intro z
    calc
      (((dotProduct z (signFirstBlock y) : ℝ) : EReal) - g (signFirstBlock z)) =
          (((dotProduct (signFirstBlock z) y : ℝ) : EReal) - g (signFirstBlock z)) := by
            rw [← dotProduct_signFirstBlock z (signFirstBlock y),
              signFirstBlock_involutive]
      _ ≤ ⨆ w : Fin (m + n) → ℝ,
          (((dotProduct w y : ℝ) : EReal) - g w) :=
        le_iSup (fun w : Fin (m + n) → ℝ ↦
          (((dotProduct w y : ℝ) : EReal) - g w)) (signFirstBlock z)
  · refine iSup_le ?_
    intro z
    have hle := le_iSup
      (fun w : Fin (m + n) → ℝ ↦
        (((dotProduct w (signFirstBlock y) : ℝ) : EReal) - g (signFirstBlock w)))
      (signFirstBlock z)
    simpa [signFirstBlock_involutive, dotProduct_signFirstBlock] using hle

private lemma packedGraph_biconjugate_eq {m n : Nat}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF_closed : LowerSemicontinuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2)) :
    ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate (bifunctionGraphFunction F)) =
      bifunctionGraphFunction F := by
  let pack : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ) :=
    Fin.appendLinearEquiv m n
  let pairMap := pack.symm
  have hsplit : Continuous pairMap :=
    pairMap.toContinuousLinearEquiv.continuous
  have hclosed : LowerSemicontinuous (bifunctionGraphFunction F) :=
    hF_closed.comp hsplit
  have hconvE : is_convex_function (bifunctionGraphFunction F) := by
    exact (is_convex_function_precompose_linearMap
        (A := pairMap.toLinearMap)
        (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2) hF_convex)
  have hconv : ConvexFunction (bifunctionGraphFunction F) := by
    change Convex ℝ (realEpigraph (bifunctionGraphFunction F)) at hconvE
    change Convex ℝ (epigraph Set.univ (bifunctionGraphFunction F))
    rwa [epigraph_univ_eq_realEpigraph]
  have hnobot : ∀ z, bifunctionGraphFunction F z ≠ (⊥ : EReal) := by
    intro z
    exact hF_proper.ne_bot (pairMap z)
  exact fenchelConjugate_biconjugate_eq_of_closedConvex (m + n)
    (bifunctionGraphFunction F) hclosed hconv hnobot

/-- Applying the signed inverse adjoint twice recovers a jointly lower semicontinuous,
proper convex coordinate bifunction. -/
theorem inverseAdjoint_involutive {m n : Nat}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF_closed : LowerSemicontinuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2)) :
    inverseAdjoint (inverseAdjoint F) = F := by
  funext u x
  rw [inverseAdjoint_apply]
  have hgraph :
      bifunctionGraphFunction (inverseAdjoint F) =
        fun z ↦ ERealConvex.fenchelConjugate (bifunctionGraphFunction F) (signFirstBlock z) := by
    funext z
    unfold bifunctionGraphFunction inverseAdjoint
    congr 1
  rw [hgraph]
  have hdual : Fin.append (-u) x = signFirstBlock (Fin.append u x) := by
    ext i
    cases i using Fin.addCases <;>
      simp [signFirstBlock]
  rw [hdual, conjugate_precomp_signFirstBlock,
    packedGraph_biconjugate_eq F hF_closed hF_proper hF_convex]
  simp [bifunctionGraphFunction]

end Bifunction
