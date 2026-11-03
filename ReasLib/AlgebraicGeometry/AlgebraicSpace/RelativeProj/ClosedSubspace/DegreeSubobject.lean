/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.ClosedSubspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.FiniteTypeGeneration

/-!
# Quotients of relative Proj by a finite-type degree subobject

A closed subspace of `underline{Proj}_X(𝒜)` is cut out by a single
nonnegative degree subobject `G ⊂ 𝒜_d` when the corresponding quotient
presentation is universal among graded-algebra maps that kill `G`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

section

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

variable {Z : AlgebraicSpace S} 
variable [IsClosedImmersion i]

namespace ClosedSubspaceQuotient

end ClosedSubspaceQuotient

end

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
