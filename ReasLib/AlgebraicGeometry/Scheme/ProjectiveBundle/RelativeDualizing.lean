/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Proper
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.TwistCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure

/-!
# Relative duality imports for projective bundles

This module brings together relative projective space, properness of projective
bundles, and the cohomology of their integral twists. It also reexports
derived-category infrastructure for quasi-coherent modules, including the
structure sheaf, right adjoints to derived pushforward, and cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {Y P : Scheme.{u}}

end AlgebraicGeometry.Scheme.ProjectiveBundle

namespace AlgebraicGeometry.ProjectiveSpaceOver

variable {Y : Scheme.{u}} {n : ℕ}

end AlgebraicGeometry.ProjectiveSpaceOver

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

end AlgebraicGeometry.Scheme.ProjectiveBundle

namespace AlgebraicGeometry.ProjectiveSpaceOver

end AlgebraicGeometry.ProjectiveSpaceOver
