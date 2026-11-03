/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule
public import ReasLib.Algebra.Homology.DifferentialGradedModule.QuasiIso

/-!
# Quasi-Isomorphisms of Differential Graded Bimodules

Quasi-isomorphisms of DG bimodules are detected on the underlying right-module complexes. The
definition is exposed as a morphism property, so it can be reused directly by localization and
derived-functor APIs.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]

end DifferentialGradedBimodule
