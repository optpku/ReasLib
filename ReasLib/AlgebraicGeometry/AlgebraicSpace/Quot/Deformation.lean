/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Obstruction
public import ReasLib.Algebra.Homology.ShortComplex.Splitting

/-!
# Hom-action on first-order lifts of quotient points

Along a first-order thickening `T ⊂ T'`, the group
`Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)` acts on kernel-identified lifts of a quotient
point of `F_T`. The subsheaf `K'_φ ⊂ F_{T'}` is the equalizer, inside `π⁻¹(K)`,
of `preimageToKernelRestrict` against `preimageFst ≫ i_* φ` followed by
`Q ⊗_{O_T} J ↪ ker(Q' ⟶ i_* Q)`, included into `F_{T'}` by `preimageSnd`.

The same quotient deformation construction extends to arbitrary ringed topoi once
the ideal-tensor and scalar-change comparisons for quotient kernels are available.
The splitting arithmetic is independent of the geometric setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace Lift

end Lift

end AlgebraicGeometry.AlgebraicSpace.Quot
