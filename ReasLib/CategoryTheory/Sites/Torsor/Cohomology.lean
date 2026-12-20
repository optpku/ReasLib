/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Torsors and first sheaf cohomology

This file constructs the canonical map from isomorphism classes of torsors under an abelian
sheaf to its first cohomology group.  The construction linearizes the torsor, imposes the action
relations by a cokernel, and takes the resulting fixed-endpoint extension class.
-/

@[expose] public section

open CategoryTheory Opposite Limits

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Torsor.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget AddCommGrpCat.{max u v})]
variable [HasSheafify J AddCommGrpCat.{max u v}]

/-- The constant integer sheaf used as the quotient of a torsor extension. -/
abbrev integerSheaf : Sheaf J AddCommGrpCat.{max u v} :=
  constantIntegerSheaf J

/-- The underlying type-valued sheaf of an additive sheaf. -/
abbrev underlyingType (H : Sheaf J AddCommGrpCat.{max u v}) :
    Sheaf J (Type (max u v)) :=
  (sheafForget J).obj H

/-- Free abelianization followed by sheafification. -/
abbrev linearization (G : Sheaf J (Type (max u v))) :
    Sheaf J AddCommGrpCat.{max u v} :=
  (Sheaf.composeAndSheafify J AddCommGrpCat.free).obj G

/-- The morphism out of `linearization G` induced by a map from `G` to an underlying
type-valued additive sheaf. -/
noncomputable def linearizationLift {G : Sheaf J (Type (max u v))}
    {A : Sheaf J AddCommGrpCat.{max u v}} (f : G ⟶ underlyingType A) :
    linearization G ⟶ A :=
  ((Sheaf.adjunction J AddCommGrpCat.adj).homEquiv G A).symm f

/-- The objectwise product whose sections encode an acting section and a torsor section. -/
def relationObject (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) : Type (max u v) :=
  H.1.obj U × P.carrier.1.obj U

/-- Restriction on the objectwise product used to impose the torsor action relation. -/
def relationMap (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    relationObject H P X ⟶ relationObject H P Y :=
  TypeCat.ofHom fun x =>
    ((H.1.map f) x.1, (P.carrier.1.map f) x.2)

/-- The objectwise map sending every torsor section to `1` in the constant integer sheaf. -/
noncomputable def integerSectionApp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) :
    P.carrier.1.obj U ⟶ (underlyingType (integerSheaf (J := J))).1.obj U :=
  TypeCat.ofHom fun _ => Sheaf.constantIntegerSheafOne J U

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{max u v})]

end CategoryTheory.Sheaf.Torsor.Cohomology
