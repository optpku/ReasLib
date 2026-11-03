/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeProjFromSections.DegreeOne
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.GeneratedByDegreeOne

/-!
# Criteria for relative very ampleness

This module compares relative very ampleness with its open-local form, with relative projective
section maps from algebras generated in degree one, and with the morphism classified by the
canonical pullback-pushforward counit.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)

namespace HasCanonicalPushforwardImmersion

end HasCanonicalPushforwardImmersion

namespace DegreeOnePresentation

end DegreeOnePresentation

end

end AlgebraicGeometry
