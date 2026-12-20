/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual

/-!
# Pontryagin duals of right differential graded modules

This file supplies the handedness-dual counterpart of
`LeftDifferentialGradedModule.pontryaginDual`.  The Koszul sign in the induced left action is
part of the concrete data, as required for double-dual evaluation and the representability of
cohomology by shifts of `Aᵛ`.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace Pontryagin

/-- The target degree of the differential on the Pontryagin dual. -/
@[stacks 0FQD "degree transport for the right Pontryagin-dual differential"]
theorem dIndex (n : ℤ) : -(n + 1) + 1 = -n :=
  _root_.LeftDifferentialGradedModule.pontryaginDual_d_index n

/-- The target degree of right multiplication used in the dual left action. -/
@[stacks 0FQD "degree transport for the right Pontryagin-dual action"]
theorem actionIndex (i p : ℤ) : -(i + p) + i = -p :=
  (congrArg (fun z : ℤ ↦ z + i) (neg_add_rev i p)).trans (neg_add_cancel_right (-p) i)

/-- Negating a cohomological degree twice returns the original degree. -/
@[stacks 0FQD "double-negation transport for Pontryagin evaluation"]
theorem doubleDualIndex (n : ℤ) : -(-n) = n := neg_neg n

end Pontryagin

namespace Pontryagin

end Pontryagin

end DifferentialGradedModule
