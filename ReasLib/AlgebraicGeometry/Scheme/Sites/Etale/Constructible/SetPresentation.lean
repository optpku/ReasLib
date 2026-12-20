/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Basic.Finite.Defs

/-!
# Finite presentations by sheafified representables

For sheaves of sets on the small étale site, this module defines two presentation
predicates. The first asks for an isomorphism to a finite coproduct of sheafified
representables attached to quasi-compact, quasi-separated étale objects. The
second asks for an isomorphism to the coequalizer of two parallel arrows between
such finite coproducts.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [HasCoproducts.{u} (Sheaf X.smallEtaleTopology (Type (u + 1)))]

/-- A sheaf of sets on the small étale site is a finite coproduct of sheafified representables
associated to quasi-compact and quasi-separated étale objects. -/
def IsFiniteCoproductOfQcQsSheafifiedRepresentable
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Etale),
    (∀ i, (CompactSpace (U i).left ∧ QuasiSeparatedSpace (U i).left)) ∧
      Nonempty (F ≅ ∐ fun i ↦ X.smallEtaleTopology.sheafifiedRepresentable (U i))

/-- A sheaf of sets on the small étale site has a finite coequalizer presentation by sheafified
representables associated to quasi-compact and quasi-separated étale objects. -/
def IsCoequalizerOfQcQsSheafifiedRepresentable
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) : Prop :=
  ∃ (F0 F1 : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (f g : F1 ⟶ F0) (_ : HasCoequalizer f g),
    IsFiniteCoproductOfQcQsSheafifiedRepresentable F0 ∧
      IsFiniteCoproductOfQcQsSheafifiedRepresentable F1 ∧
        Nonempty (F ≅ coequalizer f g)

end CategoryTheory.Sheaf
