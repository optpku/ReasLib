/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule

/-!
# Bimodules as Modules over an Enveloping DGA

The canonical model of differential graded bimodules makes the enveloping-algebra
classification definitional, while retaining a named equivalence for categorical downstream use.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]

end DifferentialGradedBimodule
