/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Composition
public import ReasLib.Analysis.Convex.Bifunction.Domain.CoordinateAdjoint
import ReasLib.Data.EReal.WeightedExtrema

/-!
# Coordinate adjoints of bifunction compositions

The signed dot-product pairing identifies each real coordinate vector with the
algebraic dual functional given by pairing against its negative. This identification
expresses the supremal composition of two bifunction adjoints as a supremum over
middle coordinate vectors. Equality with the adjoint of the primal composition and
attainment at a middle dual functional then transfer to signed coordinates.

If the two primal middle domains have intersecting intrinsic interiors, the adjoint
of the convex composition never takes the value `⊤`. The module also bounds the
infimal composition of the inverse adjoints above by the inverse of their supremal
composition, including for infinite summands.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- Supremal composition of the evaluation-pairing adjoints at signed dual vectors equals
the coordinate supremal composition, using signed coordinates for the middle functional. -/
theorem composeSup_adjoint_signed_apply
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (y : Fin p → ℝ) (u : Fin m → ℝ) :
    bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun)
        (dotProductEquiv ℝ (Fin p) (-y))
        (dotProductEquiv ℝ (Fin m) (-u)) =
      ⨆ x : Fin n → ℝ,
        adjointOfConvexBifunction ⟨(G.toFun : (Fin n → ℝ) → (Fin p → ℝ) → EReal), hG_properConvex.1⟩ y x +
          adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u := by
  let signed : (Fin n → ℝ) ≃ Module.Dual ℝ (Fin n → ℝ) :=
    ((LinearEquiv.neg ℝ).trans (dotProductEquiv ℝ (Fin n))).toEquiv
  rw [bifunctionComposeSupGeneric]
  rw [← Equiv.iSup_comp (g := fun xStar =>
    bifunctionAdjoint G.toFun (dotProductEquiv ℝ (Fin p) (-y)) xStar +
      bifunctionAdjoint F.toFun xStar (dotProductEquiv ℝ (Fin m) (-u))) signed]
  simp only [adjointOfConvex_eq_signedDual hG_properConvex.1,
    adjointOfConvex_eq_signedDual hF_properConvex.1]
  rfl

/-- Equality between the composed adjoint and supremal composition, together with
attainment at a middle algebraic-dual functional, gives equality and attainment
in signed coordinates. -/
theorem coordinateAdjoint_compose_eq_and_attains_of_dual
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (hComposeConvex : ConvexBifunction (bifunctionCompose G F))
    (y : Fin p → ℝ) (u : Fin m → ℝ)
    (hEq :
      bifunctionAdjoint (bifunctionCompose G F) (dotProductEquiv ℝ (Fin p) (-y))
        (dotProductEquiv ℝ (Fin m) (-u)) =
      bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun)
        (dotProductEquiv ℝ (Fin p) (-y)) (dotProductEquiv ℝ (Fin m) (-u)))
    (hAttains : ∃ xStar : Module.Dual ℝ (Fin n → ℝ),
      bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun)
        (dotProductEquiv ℝ (Fin p) (-y)) (dotProductEquiv ℝ (Fin m) (-u)) =
      bifunctionAdjoint G.toFun (dotProductEquiv ℝ (Fin p) (-y)) xStar +
        bifunctionAdjoint F.toFun xStar (dotProductEquiv ℝ (Fin m) (-u))) :
    adjointOfConvexBifunction ⟨bifunctionCompose G F, hComposeConvex⟩ y u =
        (⨆ x : Fin n → ℝ,
          adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
            adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u) ∧
      ∃ x : Fin n → ℝ,
        (⨆ x' : Fin n → ℝ,
          adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x' +
            adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x' u) =
          adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
            adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u := by
  have hSup := composeSup_adjoint_signed_apply F G hF_properConvex hG_properConvex y u
  have hComp := congrFun (congrFun (adjointOfConvex_eq_signedDual hComposeConvex) y) u
  refine ⟨hComp.trans (hEq.trans hSup), ?_⟩
  obtain ⟨xStar, hxStar⟩ := hAttains
  let x := -((dotProductEquiv ℝ (Fin n)).symm xStar)
  refine ⟨x, hSup.symm.trans ?_⟩
  rw [hxStar, adjointOfConvex_eq_signedDual hG_properConvex.1,
    adjointOfConvex_eq_signedDual hF_properConvex.1]
  simp [x]

/-- If the primal middle domains have intersecting intrinsic interiors, the adjoint of
the convex composition avoids positive infinity at every coordinate pair. -/
theorem coordinateAdjoint_compose_ne_top_of_ri
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hComposeConvex : ConvexBifunction (bifunctionCompose G F))
    (hri :
      (intrinsicInterior ℝ (bifunctionDomBot (bifunctionInverse F.toFun)) ∩
          intrinsicInterior ℝ (bifunctionDom G.toFun)).Nonempty) :
    ∀ y : Fin p → ℝ, ∀ u : Fin m → ℝ,
      adjointOfConvexBifunction ⟨bifunctionCompose G F, hComposeConvex⟩ y u ≠ (⊤ : EReal) := by
  obtain ⟨x, hxF, hxG⟩ := hri
  have hxF' := intrinsicInterior_subset hxF
  rw [domBot_inverse] at hxF'
  obtain ⟨u, hu⟩ := hxF'
  obtain ⟨y, hy⟩ := intrinsicInterior_subset hxG
  apply coordinateAdjoint_ne_top_of_primalWitness hComposeConvex
  refine ⟨u, y, ne_of_lt ?_⟩
  rw [bifunctionCompose_apply]
  exact (iInf_le _ x).trans_lt (lt_top_iff_ne_top.mpr (EReal.add_ne_top hu hy))

/-- The infimal composition of the inverses of two coordinate adjoints is bounded above
by the inverse of their supremal composition. The bound holds even for infinite summands. -/
theorem inf_inverseAdjoints_le_inverse_composeSup
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    (fun u y =>
      ⨅ x : Fin n → ℝ,
        bifunctionInverse (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) u x +
          bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩) x y) ≤
      bifunctionInverse
        (fun y u =>
          ⨆ x : Fin n → ℝ,
            adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
              adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u) := by
  intro u y
  change (⨅ x : Fin n → ℝ,
      bifunctionInverse (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) u x +
        bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩) x y) ≤
    -(⨆ x : Fin n → ℝ,
      adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
        adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u)
  calc
    (⨅ x : Fin n → ℝ,
      bifunctionInverse (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) u x +
        bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩) x y)
        ≤ ⨅ x : Fin n → ℝ,
            -(adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
              adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u) := by
          refine iInf_mono ?_
          intro x
          simpa [bifunctionInverse, add_comm] using
            (EReal.neg_add_neg_le_neg_add
              (x := adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x)
              (y := adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u))
    _ = -(⨆ x : Fin n → ℝ,
          adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
            adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u) := by
          symm
          simpa using
            (EReal.neg_iSup_neg
              (f := fun x : Fin n → ℝ =>
                -(adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x +
                  adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩ x u)))

end Bifunction
