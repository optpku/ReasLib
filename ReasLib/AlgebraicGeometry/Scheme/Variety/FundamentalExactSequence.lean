/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Units
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.EtaleOrders

/-!
# Closed-point sheaves for the étale fundamental exact sequence

For a smooth curve over an algebraically closed field, this file defines
the skyscraper sheaf of integers on the small étale site at each closed
point. It is the direct image of the constant integer sheaf along the
map from the spectrum of the point's residue field.

The file forms the coproduct of these sheaves and defines its comparison
map to the product. The map from each summand to the corresponding
factor is the identity, and all other components are zero.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale.Small
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.MultiplicativeGroup

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify
    (Spec (X.left.residueField (genericPoint X.left))).smallEtaleTopology
    AddCommGrpCat.{u}]

variable (x : X.left) (hx : x ∈ closedPoints X.left)
variable [HasSheafify (Spec (X.left.residueField x)).smallEtaleTopology AddCommGrpCat.{u}]

/-- The direct image of the constant integer sheaf at a closed point. -/
def closedPointConstantZPushforward :
    Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (closedPointInclusion X x hx)).sheafPushforwardContinuous
      AddCommGrpCat.{u} X.left.smallEtaleTopology
      (Spec (X.left.residueField x)).smallEtaleTopology).obj
    ((constantSheaf (Spec (X.left.residueField x)).smallEtaleTopology
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))

variable [∀ x : ClosedPoint X,
    HasSheafify (Spec (X.left.residueField x.1)).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproduct fun x : ClosedPoint X =>
    closedPointConstantZPushforward X x.1 x.2]

/-- The coproduct of all closed-point constant integer skyscraper sheaves. -/
def closedPointsCoproduct : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u} :=
  ∐ fun x : ClosedPoint X => closedPointConstantZPushforward X x.1 x.2

variable [IsLocallyNoetherian X.left]

/-- The family of closed-point skyscraper sheaves indexed by closed points. -/
abbrev closedPointSkyscraperFamily : ClosedPoint X →
    Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u} :=
  fun x => closedPointConstantZPushforward X x.1 x.2

/-- The coproduct-to-product comparison for the closed-point family. -/
def closedPointsCoproductToProduct
    [HasProduct fun x : ClosedPoint X => closedPointConstantZPushforward X x.1 x.2] :
    closedPointsCoproduct X ⟶ Limits.piObj (closedPointSkyscraperFamily X) :=
  Sigma.desc fun b =>
    Pi.lift fun c =>
      @dite _ (b = c) (Classical.decEq _ b c)
        (fun h => eqToHom (congrArg (closedPointSkyscraperFamily X) h))
        (fun _ => 0)

end AlgebraicGeometry.SchemeOverField
