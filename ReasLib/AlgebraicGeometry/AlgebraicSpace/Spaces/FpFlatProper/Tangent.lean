/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.Algebra.Category.ModuleCat.LinearLift
public import ReasLib.AlgebraicGeometry.GroupoidsOver.TrivialDeformation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Pushout

/-!
# Tangent and infinitesimal functors of finite-presentation, flat, proper spaces

Square-zero lifts define the tangent functor by isomorphism classes.
Automorphisms of the trivial deformation fixing the residue arrow define the
infinitesimal functor. Both have canonical module-valued linear lifts.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory hiding Linear
open AlgebraicGeometry Functor Limits ZeroObject
open AlgebraicGeometry.AlgebraicSpace.Spaces
open AlgebraicGeometry.GroupoidsOver
  (trivSqZero trivSqZeroHom trivSqZeroInl trivSqZeroMap specTrivSqZero
     specOverInl   specOverHom)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces
namespace FpFlatProperGroupoids

variable {S : Scheme.{u}} {k : Type u} [Field k]
variable (kToS : Spec (CommRingCat.of k) ⟶ S)

end FpFlatProperGroupoids
end AlgebraicGeometry.AlgebraicSpace.Spaces
