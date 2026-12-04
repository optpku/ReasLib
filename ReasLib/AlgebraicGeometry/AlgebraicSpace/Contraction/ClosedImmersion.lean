/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Solution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.ComplementMap
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong.Scheme
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion

/-!
# Closed immersions and contraction solutions

This module collects imports for contraction solutions of algebraic spaces,
maps on open complements, and restriction of scheme completions to opens.
It also re-exports the closed immersion theory for presheaves over schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
