/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stalk

/-!
# Stalks at distinguished points of fibres

This leaf owns the local rings and canonical maps attached to the point of a
scheme-theoretic fibre determined by a point of the source.  It is independent
of tangent- and cotangent-space constructions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The local ring of the scheme-theoretic fibre `X_{f(x)}` at the point
`f.asFiber x` determined by `x`. -/
abbrev fiberStalkAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : CommRingCat :=
  (f.fiber (f x)).presheaf.stalk (f.asFiber x)

/-- The residue field of the distinguished fibre point `f.asFiber x`. -/
abbrev fiberResidueFieldAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : CommRingCat :=
  (f.fiber (f x)).residueField (f.asFiber x)

/-- The map from `κ(f(x))` to the stalk of the fibre at its distinguished
point, induced by the morphism from that fibre to `Spec κ(f(x))`. -/
noncomputable def fiberBaseResidueFieldToStalk
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    S.residueField (f x) ⟶ fiberStalkAt f x := by
  let e :
      (Spec (S.residueField (f x))).presheaf.stalk
          (IsLocalRing.closedPoint (S.residueField (f x))) ⟶
        (Spec (S.residueField (f x))).presheaf.stalk
          ((f.fiberToSpecResidueField (f x)) (f.asFiber x)) :=
    ((Spec (S.residueField (f x))).presheaf.stalkCongr
      (.of_eq (Scheme.Hom.fiberToSpecResidueField_apply f (f x) (f.asFiber x)).symm)).hom
  let phi1 :
      S.residueField (f x) ⟶
        (Spec (S.residueField (f x))).presheaf.stalk
          (IsLocalRing.closedPoint (S.residueField (f x))) :=
    (AlgebraicGeometry.stalkClosedPointIso (S.residueField (f x))).inv
  let phi2 :
      S.residueField (f x) ⟶
        (Spec (S.residueField (f x))).presheaf.stalk
          ((f.fiberToSpecResidueField (f x)) (f.asFiber x)) :=
    phi1 ≫ e
  exact phi2 ≫ (f.fiberToSpecResidueField (f x)).stalkMap (f.asFiber x)

/-- The point `f.asFiberHom x : Spec κ(x) ⟶ X_{f(x)}` induces a morphism
from the stalk of the fibre to the source residue field `κ(x)`. -/
noncomputable def fiberStalkToSourceResidueField
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    fiberStalkAt f x ⟶ X.residueField x := by
  let e :
      fiberStalkAt f x ⟶
        (f.fiber (f x)).presheaf.stalk
          ((f.asFiberHom x) (IsLocalRing.closedPoint (X.residueField x))) :=
    ((f.fiber (f x)).presheaf.stalkCongr
      (.of_eq (f.asFiberHom_apply x (IsLocalRing.closedPoint (X.residueField x))))).inv
  exact e ≫ Scheme.stalkClosedPointTo (f.asFiberHom x)

/-- The fibre inclusion induces a morphism from the source stalk at `x` to
the stalk of the fibre at its distinguished point. -/
noncomputable def sourceStalkToFiberStalk
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    X.presheaf.stalk x ⟶ fiberStalkAt f x :=
  let e : X.presheaf.stalk x ⟶ X.presheaf.stalk ((f.fiberι (f x)) (f.asFiber x)) :=
    ((X.presheaf.stalkCongr (.of_eq (by simp))).inv)
  e ≫ (f.fiberι (f x)).stalkMap (f.asFiber x)

/-- The base residue field `κ(f(x))` acts on the stalk of the fibre. -/
noncomputable instance fiberStalkBaseResidueFieldAlgebra
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Algebra (S.residueField (f x)) (fiberStalkAt f x) :=
  (fiberBaseResidueFieldToStalk f x).hom.toAlgebra

/-- The residue field of the distinguished fibre point is an algebra over its
local ring through the ordinary residue morphism. -/
noncomputable instance fiberStalkFiberResidueFieldAlgebra
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Algebra (fiberStalkAt f x) (fiberResidueFieldAt f x) :=
  ((f.fiber (f x)).residue (f.asFiber x)).hom.toAlgebra

/-- The stalk of the fibre acts on the source residue field through the
distinguished fibre point. -/
noncomputable instance fiberStalkSourceResidueFieldAlgebra
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Algebra (fiberStalkAt f x) (X.residueField x) :=
  (fiberStalkToSourceResidueField f x).hom.toAlgebra

/-- The source stalk acts on the stalk of the fibre through the fibre
inclusion. -/
noncomputable instance fiberStalkSourceStalkAlgebra
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Algebra (X.presheaf.stalk x) (fiberStalkAt f x) :=
  (sourceStalkToFiberStalk f x).hom.toAlgebra

end AlgebraicGeometry.Scheme.Hom
