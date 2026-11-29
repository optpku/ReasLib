/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Analysis.Convex.Cone.Closure

public section

noncomputable section

open scoped Pointwise

/-- The relative interior of a Euclidean convex cone is invariant under positive real scalings. -/
theorem ConvexCone.pos_smul_euclideanRelativeInterior_eq_self {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) (r : Real) (hr : 0 < r) :
    r • euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) =
      euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) := by
  rw [← euclideanRelativeInterior_smul n _ K.convex r, K.pos_smul_coe_eq_self r hr]

/-- The relative interior of a Euclidean convex cone, bundled as a convex cone. -/
@[expose] def ConvexCone.euclideanRelativeInterior {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    ConvexCone Real (EuclideanSpace Real (Fin n)) :=
  (convex_euclideanRelativeInterior n _ K.convex).toConvexConeOfPosSMul
    (fun r hr => (K.pos_smul_euclideanRelativeInterior_eq_self r hr).subset)

/-- The carrier of the bundled relative interior is the relative interior of the original carrier. -/
@[simp] theorem ConvexCone.coe_euclideanRelativeInterior {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    (K.euclideanRelativeInterior : Set (EuclideanSpace Real (Fin n))) =
      _root_.euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) :=
  Convex.coe_toConvexConeOfPosSMul _ _

/-- The relative interior and the closure of a Euclidean convex cone are both carriers
of convex cones. -/
theorem euclideanRelativeInterior_and_closure_convexCone (n : Nat)
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    (∃ K' : ConvexCone Real (EuclideanSpace Real (Fin n)),
        (K' : Set (EuclideanSpace Real (Fin n))) =
          euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n)))) ∧
      (∃ K' : ConvexCone Real (EuclideanSpace Real (Fin n)),
        (K' : Set (EuclideanSpace Real (Fin n))) =
          closure (K : Set (EuclideanSpace Real (Fin n)))) := by
  exact ⟨⟨K.euclideanRelativeInterior, K.coe_euclideanRelativeInterior⟩,
    ⟨K.closure, ConvexCone.coe_closure K⟩⟩
