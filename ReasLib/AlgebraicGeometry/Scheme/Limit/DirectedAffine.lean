/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Explicit affine directed limits

This leaf provides the explicit affine candidate and comparison cone for a
directed inverse diagram of affine schemes.  It complements Mathlib's generic
limit-cone API with a named `Spec (colimit Γ)` construction.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit.DirectedAffine

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})

variable [∀ i, IsAffine (D.obj i)]

/-- The explicit affine candidate `Spec (colimit (D.op ⋙ Scheme.Γ))` for a
directed inverse diagram of affine schemes. -/
noncomputable abbrev scheme : Scheme.{u} :=
  Spec (colimit (D.op ⋙ Scheme.Γ))

/-- The canonical cone from `scheme D` to the stages of `D`. -/
noncomputable abbrev cone : Cone D :=
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    D.whiskerLeft ΓSpec.adjunction.unit
  have (i : OrderDual I) : IsIso (α.app i) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  (Cone.postcompose (asIso α).inv).obj <|
    Scheme.Spec.mapCone (coneOfCoconeLeftOp (colimit.cocone (D.op ⋙ Scheme.Γ)))

/-- The explicit affine cone is a limit cone in `Scheme`. -/
@[stacks 01YW]
noncomputable def cone_isLimit : IsLimit (cone D) :=
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    D.whiskerLeft ΓSpec.adjunction.unit
  have (i : OrderDual I) : IsIso (α.app i) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  (IsLimit.postcomposeInvEquiv (asIso α) _).symm <|
    isLimitOfPreserves Scheme.Spec <|
      isLimitConeOfCoconeLeftOp (D ⋙ Scheme.Γ.rightOp) (colimit.isColimit _)

end

end AlgebraicGeometry.Scheme.Limit.DirectedAffine

namespace AlgebraicGeometry

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ {i j : OrderDual I} (f : i ⟶ j), IsAffineHom (D.map f)]

end

namespace Scheme.Limit.DirectedAffine

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

end

end Scheme.Limit.DirectedAffine

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D)
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

end

end AlgebraicGeometry
