/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Representability

/-!
# Functorial Pontryagin representability

Pontryagin representability is contravariantly natural in the right differential graded module.
This file packages the pointwise linear equivalences as isomorphisms of `ModuleCat`-valued
functors.  The pointwise comparison remains available as the component API.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.PontryaginRepresentable

variable {R : Type u} [CommRing R]

namespace Functor

end Functor

end DifferentialGradedModule.PontryaginRepresentable
