/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Subquotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# The Category of Coherent Quasicoherent Modules

Coherent quasicoherent modules on a scheme form an object property. On a locally Noetherian
scheme this property is a Serre class, and on a Noetherian scheme it admits epi lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- The object property of coherent quasicoherent modules on a scheme. -/
abbrev isCoherent (X : Scheme.{u}) : ObjectProperty (Scheme.QCoh X) :=
  (SheafOfModules.isCoherent X.ringCatSheaf).inverseImage (Scheme.QCoh.inclusion X)

namespace isCoherent

end isCoherent

end AlgebraicGeometry.Scheme.QCoh
