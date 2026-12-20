/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.RingTheory.Flatness.MittagLeffler.Presentation
import ReasLib.LinearAlgebra.TensorProduct.Domination.Surjective

/-!
# Finite-free detection of Mittag-Leffler modules

The intrinsic finite kernel-factorization condition may be tested only on finite-free source
modules. Both criteria use mutual tensor-kernel domination as their common language.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace FiniteFree

/-- Every map from a finite-free module to `M` mutually tensor-kernel dominates a map from the
same source to a finitely presented module. -/
@[stacks 05CP "finite-free kernel factorization"]
abbrev KernelFactorization (R : Type u) (M : Type v) [CommRing R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (F : ModuleCat.{max u v} R) (hF : ModuleCat.finiteFree R F)
    (f : F →ₗ[R] M),
    ∃ (Q : ModuleCat.{max u v} R) (g : F →ₗ[R] Q),
      ModuleCat.isFinitePresentation R Q ∧ g.Dominates f ∧ f.Dominates g

end FiniteFree

namespace FiniteFree

namespace KernelFactorization

end KernelFactorization

end FiniteFree

end Module.MittagLeffler
