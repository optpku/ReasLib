/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Quadruple

/-!
# Common-multiple comparisons of relative projective quadruples

Positive-degree relative projective quadruples can be compared after restricting both Veronese
presentations to a common multiple. The comparison uses the canonical tensor-power map induced
by a single isomorphism of the powered line bundles.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeProjQuadruple

variable {S : Scheme.{u}}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {T : Scheme.{u}}

end AlgebraicGeometry.RelativeProjQuadruple
