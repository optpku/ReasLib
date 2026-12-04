/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Base change and objects supported on closed subsets

This module brings together the derived adjunction for quasicoherent cohomology,
derived modules supported on closed subsets, the cohomology condition defining
`DerivedQCoh`, and categorical base change for adjunctions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
variable (a : DerivedQCoh Y ⥤ DerivedQCoh X)
variable
  (aV : DerivedQCoh V.toScheme ⥤ DerivedQCoh U.toScheme)
  (jPush : DerivedQCoh V.toScheme ⥤ DerivedQCoh Y)
  (jPrimePush : DerivedQCoh U.toScheme ⥤ DerivedQCoh X)

  (baseChangeIso :
    aV ⋙ jPrimePush ≅ jPush ⋙ a)

end AlgebraicGeometry.Scheme.DerivedQCoh
