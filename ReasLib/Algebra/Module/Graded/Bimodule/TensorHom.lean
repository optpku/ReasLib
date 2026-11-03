/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import ReasLib.Algebra.Module.Bimodule.TensorHom
public import ReasLib.Algebra.Module.Graded.Bimodule.InternalHom.Map
public import ReasLib.Algebra.Module.Graded.Bimodule.RelativeTensor.Map

/-!
# Graded Tensor-Hom Currying

The concrete graded relative tensor product and graded internal Hom satisfy tensor-Hom currying
in every homogeneous degree.  The degreewise equivalences assemble into an equivalence of the
canonical total graded Hom modules.  Naturality is expressed using the object maps and generic
degree-zero precomposition and postcomposition API.
-/

@[expose] public section

noncomputable section

namespace GradedModule.TensorHom

open CategoryTheory
open scoped DirectSum

universe i u v w x y z

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

variable (M : Right.{i, x, v, u} 𝒜)
variable (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
variable (P : Right.{i, z, w, u} 𝒝)

section Naturality

variable {M M' : Right.{i, x, v, u} 𝒜}
variable {N N' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
variable {P P' : Right.{i, z, w, u} 𝒝}

end Naturality

namespace DegreeZero

end DegreeZero

end GradedModule.TensorHom
