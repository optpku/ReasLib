/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Principal.CohomologyDiagram
public import ReasLib.CategoryTheory.End.Power
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FlatPullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

/-!
# Principal derived completion and scheme cohomology

This module re-exports the algebraic comparison between principal-adic
completion of cohomology and cohomology of principal derived completion,
along with towers built from powers of an endomorphism. On the scheme side
it exposes linear global sections and the interfaces for global sections
of perfect complexes under flat pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open CategoryTheory.End.Power CategoryTheory.Linear.PrincipalPower
open CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalCompletion

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

namespace CohomologyDiagram

end CohomologyDiagram

end AlgebraicGeometry.Scheme.PrincipalCompletion
