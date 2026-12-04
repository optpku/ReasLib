/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Transport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen

/-!
# Solutions to Artin contraction problems

This module collects the standing data for Artin contractions, transport of
formal completions along closed subsets, and proper morphisms of algebraic
spaces. It also re-exports the condition that a morphism restrict to an
isomorphism over an open, such as the complement of a closed subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

namespace SolutionFor

variable  {X : AlgebraicSpace S}

end SolutionFor

end ContractionSituation

end AlgebraicGeometry.AlgebraicSpace
