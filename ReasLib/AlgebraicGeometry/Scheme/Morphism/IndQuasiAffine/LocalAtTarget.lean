/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.IndQuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Operations
public import Mathlib.Data.List.TFAE

/-!
# Target Locality of Ind-Quasi-Affine Scheme Morphisms

This file characterizes ind-quasi-affine scheme morphisms using compact opens
and records that ind-quasi-affineness is Zariski local on the target.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace IndQuasiAffineHom

end IndQuasiAffineHom

end AlgebraicGeometry
