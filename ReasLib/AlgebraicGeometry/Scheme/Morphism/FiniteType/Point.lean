/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite type points of a scheme

A point of a scheme is of finite type when its canonical residue-field point is a finite-type
morphism. This module also characterizes finite-type field-valued points through affine coordinate
rings and residue-field extensions.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory

/-- A point is of finite type when its canonical residue-field morphism is of finite type. -/
@[stacks 02J1 "finite type point"]
abbrev IsFiniteTypePoint {S : Scheme.{u}} (s : S) : Prop :=
  Scheme.Hom.FiniteType (S.fromSpecResidueField s)

/-- Unfold the finite type point predicate into the canonical residue-field morphism condition. -/
theorem isFiniteTypePoint_iff {S : Scheme.{u}} (s : S) :
    IsFiniteTypePoint s ↔ Scheme.Hom.FiniteType (S.fromSpecResidueField s) :=
  Iff.rfl

/-- The set of finite type points of a scheme. -/
@[stacks 02J1 "set of finite type points"]
def finiteTypePoints (S : Scheme.{u}) : Set S :=
  { s | IsFiniteTypePoint s }

/-- Membership in `finiteTypePoints S` is the finite type point property. -/
theorem mem_finiteTypePoints_iff (S : Scheme.{u}) (s : S) :
    s ∈ finiteTypePoints S ↔ IsFiniteTypePoint s :=
  Iff.rfl

namespace Scheme.Hom.FieldValuedPoint

variable {S : Scheme.{u}} {k : Type u} [Field k]

/-- A field-valued point has a finite coordinate-ring map on an affine open when it factors
through that open and the induced map on global sections is finite. -/
def HasFiniteCoordinateRingMapOnAffineOpen
    (f : Spec (CommRingCat.of k) ⟶ S) : Prop :=
  ∃ U : S.affineOpens,
    ∃ g : Spec (CommRingCat.of k) ⟶ S.restrict (U : S.Opens).isOpenEmbedding,
      g ≫ S.ofRestrict (U : S.Opens).isOpenEmbedding = f ∧
        (CommRingCat.Hom.hom (appTop g)).Finite

/-- A field-valued point has a finite coordinate-ring map on an affine open exactly when it
admits the corresponding affine-open factorization with finite induced map. -/
theorem hasFiniteCoordinateRingMapOnAffineOpen_iff
    (f : Spec (CommRingCat.of k) ⟶ S) :
    HasFiniteCoordinateRingMapOnAffineOpen f ↔
      ∃ U : S.affineOpens,
        ∃ g : Spec (CommRingCat.of k) ⟶ S.restrict (U : S.Opens).isOpenEmbedding,
          g ≫ S.ofRestrict (U : S.Opens).isOpenEmbedding = f ∧
            (CommRingCat.Hom.hom (appTop g)).Finite :=
  Iff.rfl

/-- A field-valued point has closed image with finite residue extension on an affine open when it
factors through that open, its image there is closed, and the induced residue-field extension is
finite. -/
def HasClosedImageWithFiniteResidueExtensionOnAffineOpen
    (f : Spec (CommRingCat.of k) ⟶ S) : Prop :=
  ∃ U : S.affineOpens,
    ∃ g : Spec (CommRingCat.of k) ⟶ S.restrict (U : S.Opens).isOpenEmbedding,
      g ≫ S.ofRestrict (U : S.Opens).isOpenEmbedding = f ∧
        closedPointImage g ∈ closedPoints (S.restrict (U : S.Opens).isOpenEmbedding) ∧
          HasFiniteResidueFieldExtension g

/-- A field-valued point has closed image with finite residue extension on an affine open exactly
when it admits the corresponding affine-open factorization. -/
theorem hasClosedImageWithFiniteResidueExtensionOnAffineOpen_iff
    (f : Spec (CommRingCat.of k) ⟶ S) :
    HasClosedImageWithFiniteResidueExtensionOnAffineOpen f ↔
      ∃ U : S.affineOpens,
        ∃ g : Spec (CommRingCat.of k) ⟶ S.restrict (U : S.Opens).isOpenEmbedding,
          g ≫ S.ofRestrict (U : S.Opens).isOpenEmbedding = f ∧
            closedPointImage g ∈ closedPoints (S.restrict (U : S.Opens).isOpenEmbedding) ∧
              HasFiniteResidueFieldExtension g :=
  Iff.rfl

end Scheme.Hom.FieldValuedPoint

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry
