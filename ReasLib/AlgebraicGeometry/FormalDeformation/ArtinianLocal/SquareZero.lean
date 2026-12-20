/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Square-zero extensions `k[I]` in `ArtinianLocalAlgCat`

For a finite `k`-module `I`, the trivial square-zero extension `TrivSqZeroExt k I` bundles
as the object `k[I]` of `C_Λ`, together with the canonical projection onto the residue field
`k`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

namespace ArtinianLocalAlgCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- Opposite scalars on a `k`-module, using that `k` is commutative. -/
instance (priority := 100) instModuleOp {I : Type u} [AddCommGroup I] [Module k I] :
    Module kᵐᵒᵖ I :=
  Module.compHom I ((RingHom.id k).fromOpposite mul_comm)

/-- Scalar actions of `k` and `kᵐᵒᵖ` agree on a `k`-module. -/
instance (priority := 100) instIsCentralScalar {I : Type u} [AddCommGroup I] [Module k I] :
    IsCentralScalar k I where
  op_smul_eq_smul _ _ := rfl

/-- The trivial square-zero extension is a `Λ`-algebra via the composite `Λ → k → k[I]`.
Priority is below the canonical `k`-algebra instance `algebra' k k I`. -/
instance (priority := 80) instAlgebra_squareZero {I : Type u} [AddCommGroup I] [Module k I] :
    Algebra Λ (TrivSqZeroExt k I) :=
  RingHom.toAlgebra ((algebraMap k (TrivSqZeroExt k I)).comp (algebraMap Λ k))

variable (Λ k)

end ArtinianLocalAlgCat
