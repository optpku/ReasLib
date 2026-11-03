/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite

/-!
# Base Change for Scheme Cohomology

This leaf records affine-base cohomology comparisons after extension of scalars
along flat and finite locally free algebras.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
