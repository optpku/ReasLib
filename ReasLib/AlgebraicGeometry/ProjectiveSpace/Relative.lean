/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative projective spaces

This file provides the reusable abstract model of relative projective space used when a concrete
relative `Proj` construction is not fixed.  Its defining datum is a projective-bundle structure
for the standard finite free module.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjectiveSpaceOver

end ProjectiveSpaceOver

end AlgebraicGeometry
