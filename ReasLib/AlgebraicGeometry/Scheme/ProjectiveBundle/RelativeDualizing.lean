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
