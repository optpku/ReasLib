/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Rank over a fraction field

Extending scalars from an integral domain to its fraction field turns a
module into a vector space. Its dimension over the fraction field equals the
original module's cardinal rank, with no finite generation hypothesis.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Module

variable {R : Type u} [CommRing R] [IsDomain R]
variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

/-- Cardinal module rank is dimension after extension to the fraction field. -/
theorem rank_fractionRing_tensor (R M : Type u) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] :
    Module.rank (FractionRing R) (FractionRing R ⊗[R] M) = Module.rank R M :=
  (TensorProduct.isBaseChange R M (FractionRing R)).rank_eq

end Module
