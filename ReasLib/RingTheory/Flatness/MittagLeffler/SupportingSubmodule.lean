/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import ReasLib.RingTheory.Flatness.MittagLeffler.Properties

@[expose] public section

/-!
# Supporting Submodules of Tensors

@stack 059S
@stack 0AS6

The predicate `Submodule.SupportsTensor` names the recurring image condition for a tensor.  The
main API characterizes flat Mittag-Leffler modules by existence of least supporting submodules and
keeps the stronger finite-support theorem available independently.
-/

open scoped TensorProduct

universe u v w

namespace Submodule

section

variable {R : Type u} [CommSemiring R]
variable {F : Type v} {M : Type w}
variable [AddCommMonoid F] [Module R F] [AddCommMonoid M] [Module R M]

/-- A submodule supports a tensor when the tensor comes from its inclusion in the left factor. -/
@[stacks 059S "supporting submodule of a tensor"]
def SupportsTensor (N : Submodule R F) (x : F ⊗[R] M) : Prop :=
  x ∈ LinearMap.range (N.subtype.rTensor M)

end

end Submodule

namespace Module.MittagLeffler

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : Type w} [AddCommGroup F] [Module R F]

end

end Module.MittagLeffler
