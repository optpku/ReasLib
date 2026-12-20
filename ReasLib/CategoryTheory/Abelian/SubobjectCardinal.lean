/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.SetTheory.Cardinal.LowerInitialSegment
public import ReasLib.CategoryTheory.Abelian.QuotientRepresentatives
public import ReasLib.CategoryTheory.Generator.Subobject
public import ReasLib.CategoryTheory.Subobject.Cardinal

@[expose] public section

/-!
# Objects with Bounded Subobject Cardinality

A separator presents an object with bounded subobject lattice as a quotient of a bounded
coproduct.  Combining all lower-universe coproduct sizes with quotient representatives gives a
small family covering every such object up to isomorphism.
-/

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- The object property of having at most `kappa` subobjects. -/
@[stacks 079E "bounded subobject cardinal"]
def subobjectCardinalLE (kappa : Cardinal.{max u v}) : ObjectProperty C :=
  fun M ↦ Cardinal.mk (Subobject M) ≤ kappa

namespace SubobjectCardinal

end SubobjectCardinal
end CategoryTheory.ObjectProperty

namespace CategoryTheory.IsSeparator

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {U : C}

end CategoryTheory.IsSeparator

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Quotient representatives of all coproducts of `U` indexed by lower-universe cardinals
bounded by `kappa`. -/
@[stacks 079E "bounded separator quotients"]
noncomputable def boundedSeparatorQuotients [HasCoproducts.{w} C]
    (U : C) (kappa : Cardinal.{max u v}) : ObjectProperty C :=
  ObjectProperty.quotientRepresentatives
    (fun c : Cardinal.LowerInitialSegment.{w, max u v} kappa ↦
      ∐ fun _ : c.1.out ↦ U)

namespace BoundedSeparatorQuotients

variable [HasCoproducts.{w} C]

end BoundedSeparatorQuotients

namespace ObjectProperty.SubobjectCardinal

end ObjectProperty.SubobjectCardinal

end CategoryTheory
