/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Field
public import ReasLib.FieldTheory.Galois.Cohomology.BrauerVanishing
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Curve

/-!
# Étale cohomology of function fields and Brauer groups

This module re-exports the field étale cohomology setup, including Galois
modules and the cohomology of units. It brings together the Brauer group
and crossed-product constructions with Tsen's theorem for function fields
of curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action.ModuleCat

universe u

noncomputable section

namespace GaloisCohomology

end GaloisCohomology

namespace AlgebraicGeometry.Scheme.Etale.Small

end AlgebraicGeometry.Scheme.Etale.Small

end
