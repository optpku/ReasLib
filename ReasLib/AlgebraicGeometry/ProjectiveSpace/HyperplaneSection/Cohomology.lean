/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HyperplaneSection.Twist
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Delta
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffinePushforward

/-!
# Cohomology of twisted hyperplane-section sequences

This file applies the canonical global-cohomology delta functor to integral twists of a
hyperplane-section sequence and compares the pushforward terms with cohomology on the
hyperplane.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.CohomologicalDeltaFunctor
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {n : ℕ}

end AlgebraicGeometry
