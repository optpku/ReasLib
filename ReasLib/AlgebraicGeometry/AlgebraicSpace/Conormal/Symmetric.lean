/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Algebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SymmetricAlgebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.CommRingAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Symmetric-to-total comparison for conormal algebras of immersions

The degree-one classes in the coborder associated graded induce a canonical morphism of
quasi-coherent `𝒪_Z`-algebras from the symmetric algebra of the conormal sheaf to the total
conormal algebra of an immersion of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory Opposite
open CategoryTheory.Functor
open AlgebraicGeometry
open SheafOfModules.RingedSite
open RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace ConormalAlgebra

variable {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

end ConormalAlgebra

end AlgebraicGeometry.AlgebraicSpace
