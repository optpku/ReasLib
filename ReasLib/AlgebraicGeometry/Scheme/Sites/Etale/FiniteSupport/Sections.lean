/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Sections with finite support on the small étale site

Sections whose reduced closed support is finite over the base form an additive subgroup.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A section of `F` on the small-étale pullback `X_V` has finite support over
`V` when the reduced induced closed subscheme of its étale section support is
finite over `V`. -/
def HasFiniteSupport (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) : Prop :=
  IsFinite
    ((Scheme.ClosedSubschemeStructure.reduced
        (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)).ι ≫
      pullback.fst V.hom f)

/-- Finite support of a section is finiteness of its reduced étale section
support over the base. -/
theorem hasFiniteSupport_iff (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) :
    HasFiniteSupport f F V σ ↔
      IsFinite
        ((Scheme.ClosedSubschemeStructure.reduced
            (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)).ι ≫
          pullback.fst V.hom f) :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Etale

end
