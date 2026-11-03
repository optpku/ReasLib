/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphism Actions on a Fixed Differential Graded Module

This leaf owns the reusable degreewise form of an action of a cochain differential graded
algebra on a fixed differential graded module.  `ActionOn` is the mathlib-facing specialization
to an actual `CochainComplex`; the raw-family interface is retained for compatibility with
degreewise constructions.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace CategoryTheory.CochainComplex

end CategoryTheory.CochainComplex

namespace EndomorphismDGAHom

variable {A : CochainDGAlgebra R} {M : ℤ → ModuleCat.{v} R}
  {dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)}

end EndomorphismDGAHom

namespace LeftDifferentialGradedModule

namespace ActionOn

variable {A : CochainDGAlgebra.{u, v} R}
  {K : CochainComplex (ModuleCat.{v} R) ℤ}

end ActionOn

end LeftDifferentialGradedModule

namespace EndomorphismDGAHom

variable {A : CochainDGAlgebra.{u, v} R}
  {K : CochainComplex (ModuleCat.{v} R) ℤ}

end EndomorphismDGAHom

namespace LeftDifferentialGradedModule

namespace WithFixedUnderlying

variable {A : CochainDGAlgebra R} {M : ℤ → ModuleCat.{v} R}
  {dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)}

end WithFixedUnderlying

end LeftDifferentialGradedModule
