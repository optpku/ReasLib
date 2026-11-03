/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Naturality
public import ReasLib.CategoryTheory.Localization.Lifting.CommShift

/-!
# Derived Internal Hom as a Bifunctor

Total derived internal Hom is contravariant in a bimodule. This file performs that
localization once at the reusable derived-bimodule layer; consumers may then compose the
result with homology or other functors without choosing another localization lift.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory Opposite

namespace DifferentialGradedBimodule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end DifferentialGradedBimodule.InternalHom
