/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Analysis.Convex.Bifunction.ImageClosed
import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint

/-!
# Properness of coordinate adjoints

A finite value of a proper convex bifunction gives a finite upper bound for
the infimum defining its coordinate adjoint at every dual pair. Under
image-closedness, the Fenchel conjugate of the graph function has a finite
point. This gives a finite value of the adjoint, yielding concave properness
and nonempty effective domains for both bifunctions.

Swapping the arguments of the adjoint and negating its values yields a
proper convex bifunction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 30 and 36.
-/

public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

/-- The coordinate adjoint of a proper convex bifunction avoids top, because a finite
primal value gives a finite upper bound on the defining infimum at each dual pair. -/
theorem adjointCoord_ne_top_of_proper
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hproper : IsProperConvexBifunction F) :
    ∀ xStar uStar, adjointCoord F xStar uStar ≠ ⊤ := by
  obtain ⟨u, x, hx⟩ := hproper.2
  intro xStar uStar
  change (⨅ z : (Fin m → ℝ) × (Fin n → ℝ),
    F z.1 z.2 - ↑(z.2 ⬝ᵥ xStar) + ↑(z.1 ⬝ᵥ uStar)) ≠ ⊤
  apply ne_of_lt
  refine (iInf_le _ (u, x)).trans_lt ?_
  change F u x - ↑(x ⬝ᵥ xStar) + ↑(u ⬝ᵥ uStar) < ⊤
  rw [← EReal.coe_toReal hx.ne (hproper.1 u x), ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.coe_lt_top _

private theorem adjointCoord_eq_packedAdjoint
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hF : ConvexBifunction F)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    adjointCoord F xStar uStar = adjointOfConvexBifunction ⟨F, hF⟩ xStar uStar := by
  change (⨅ z : (Fin m → ℝ) × (Fin n → ℝ),
    F z.1 z.2 - ↑(z.2 ⬝ᵥ xStar) + ↑(z.1 ⬝ᵥ uStar)) = _
  rw [adjointOfConvexBifunction, sInf_range]

/-- The coordinate adjoint of an image-closed proper convex bifunction is proper
in the concave sense, and both existential effective domains are nonempty. -/
theorem adjointCoord_proper_and_domains_nonempty
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) (hproper : IsProperConvexBifunction F) :
    IsProperConcaveBifunction (adjointCoord F) ∧
      (convexBifunctionEffectiveDomain F).Nonempty ∧
      (concaveBifunctionEffectiveDomain (adjointCoord F)).Nonempty := by
  have hConjugate := proper_fenchelConjugate_of_proper (m + n) (properGraph_of_imageClosed F hF hproper)
  obtain ⟨w, r, hw⟩ := properConvexFunctionOn_exists_finite_point (n := m + n) hConjugate
  obtain ⟨z, hz⟩ := adjointCoordinate_surjective (m := m) (n := n) w
  have hAdjDom : (concaveBifunctionEffectiveDomain (adjointCoord F)).Nonempty := by
    refine ⟨(fun i => z (Fin.castAdd m i)), (fun j => z (Fin.natAdd n j)), ?_⟩
    rw [adjointCoord_eq_packedAdjoint F (convexBifunction_of_imageClosed hF)]
    change ⊥ < bifunctionGraphFunction
      (adjointOfConvexBifunction ⟨F, convexBifunction_of_imageClosed hF⟩) z
    rw [convexAdjointGraph_eq_neg_fenchelConjugate, hz, hw, ← EReal.coe_neg]
    exact EReal.bot_lt_coe _
  exact ⟨⟨adjointCoord_ne_top_of_proper F hproper, hAdjDom⟩, hproper.2, hAdjDom⟩

/-- Swapping the arguments and negating the values of the coordinate adjoint of an
image-closed proper convex bifunction gives a proper convex bifunction. -/
theorem bifunctionInverse_adjointCoord_isProperConvex
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) (hproper : IsProperConvexBifunction F) :
    IsProperConvexBifunction (bifunctionInverse (adjointCoord F)) := by
  obtain ⟨hNoTop, ⟨xStar, uStar, hAboveBot⟩⟩ :=
    (adjointCoord_proper_and_domains_nonempty F hF hproper).1
  refine ⟨fun u x h => hNoTop x u (EReal.neg_eq_bot_iff.mp h), ⟨uStar, xStar, ?_⟩⟩
  change -adjointCoord F xStar uStar < ⊤
  simpa using EReal.neg_lt_neg_iff.mpr hAboveBot

end Bifunction
