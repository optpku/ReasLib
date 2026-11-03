/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative.Twist
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Hyperplane-section sequences on projective space

This file defines the canonical multiplication and restriction maps associated to a section of
the tautological sheaf, packages them as a short complex, and states the existence of a section
giving a short exact complex for a coherent module over an infinite field.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {k : Type u} [Field k] {n : ℕ}

namespace ProjectiveSpaceHyperplane

end ProjectiveSpaceHyperplane

end

end AlgebraicGeometry
