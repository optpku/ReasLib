/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms of differential graded module systems

The weak equivalences of DG-module systems are the morphisms which are quasi-isomorphisms on the
underlying cochain complex at every stage.  This property is localized globally, after the
transition data has been assembled into one object.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory

namespace DifferentialGradedModule.InverseSystem

variable {R : Type u} [CommRing R]

namespace QuasiIso

end QuasiIso

end DifferentialGradedModule.InverseSystem
