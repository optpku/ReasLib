/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pseudo-coherent closure under derived tensor

The ringed-space statement is a thin specialization of the shared pseudo-coherent predicate.  The
only tensor-construction input exposed to consumers is the canonical fixed-right derivability gate.
-/

open AlgebraicGeometry CategoryTheory
open scoped RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived

end
