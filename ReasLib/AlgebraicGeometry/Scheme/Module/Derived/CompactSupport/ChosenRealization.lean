/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.TensorPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.CanonicalOpenRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Cohomology.ProperSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Cohomology

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
open DeligneSystem Cohomology
variable {k : Type u} [Field k] {X U U' : Scheme.{u}}
variable [IsNoetherian X] [IsNoetherian U] [IsNoetherian U']
variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]

namespace IdealDuality
open RingedSpace.ModuleDerived.KFlat

end IdealDuality
end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
