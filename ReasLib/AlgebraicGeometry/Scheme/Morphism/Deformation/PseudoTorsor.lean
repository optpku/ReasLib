/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Action
public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses

/-!
# The pseudo-torsor of infinitesimal deformations

The additive sheaf of infinitesimal parameters acts simply transitively on compatible local
deformations, expressed multiplicatively as a sheaf-valued pseudo-torsor.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Deformation
