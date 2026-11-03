/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.QuasiIso
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Objects of Differential Graded Bimodules

This leaf owns both derived-category interpretations of a differential graded bimodule:

* its full bimodule object, obtained by localizing modules over the enveloping DGA;
* its underlying right-module object, obtained after forgetting the left action.

The separate names prevent the right-module object used by Morita kernels from being confused
with the full bimodule object used by Hochschild cohomology.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Derived

end Derived

namespace Derived

end Derived

end DifferentialGradedBimodule
