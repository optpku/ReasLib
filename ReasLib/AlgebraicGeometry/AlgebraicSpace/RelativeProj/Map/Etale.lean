/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Algebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback

/-!
# Étale characterization of relative projective-spectrum maps of algebraic spaces

A graded algebra map determines a partial relative-Proj map, characterized up
to a unique compatible domain isomorphism by its restrictions to étale schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProjMap

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace IsChartCompatibleAlgebraIso

end IsChartCompatibleAlgebraIso

namespace EtaleChartCompatibility

end EtaleChartCompatibility

end AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
