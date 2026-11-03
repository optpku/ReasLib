/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Bimodule.RelativeTensor.Map
public import ReasLib.Algebra.Module.Graded.Bimodule.Forget
public import ReasLib.Algebra.Module.Graded.Bimodule.RelativeTensor

/-!
# Functorial Maps on Graded Relative Tensor Products

The concrete maps on relative tensor quotients preserve total degree when the input maps have
degree zero.  This file packages those maps directly as morphisms between the canonical graded
relative tensor objects and supplies their bifunctorial API.
-/

@[expose] public section

noncomputable section

namespace GradedModule.RelativeTensor

open CategoryTheory

universe i u v w x y

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

variable {M M' M'' : Right.{i, x, v, u} 𝒜}
variable {N N' N'' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}

-- The total graded Hom is a direct sum; composition on its degree-zero summands agrees
-- with composition of the underlying homogeneous maps.

namespace DegreeZero

end DegreeZero

end GradedModule.RelativeTensor
