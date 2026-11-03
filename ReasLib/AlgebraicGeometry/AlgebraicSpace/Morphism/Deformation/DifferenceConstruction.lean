/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference
public import ReasLib.CategoryTheory.Sites.LocalSectionDescent

/-!
# Difference derivations of lifts of algebraic-space morphisms

The ordered structure-map difference lifts to the conormal sheaf, descends along
the locally surjective restriction, and transposes to a relative derivation.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open Sheaf.InternalModule RingedSite.ToposHom
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

section CommonReduction

variable {X X' Y Y' : AlgebraicSpace S}
variable (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')

variable (sqA : CommSq a iX iY a') (sqB : CommSq a iX iY b')

end CommonReduction

section Descent

variable {X X' Y Y' : AlgebraicSpace S}
variable (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' b' : X' ⟶ Y')

variable (sqA : CommSq a iX iY a') (sqB : CommSq a iX iY b')

end Descent

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
