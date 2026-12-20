/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Order.SuccPred.PNat
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Subobject.Image
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal-power towers in a linear category

For an object `M` of an `R`-linear category and `f : R`, the powers of the scalar endomorphism
`f • 𝟙 M` give canonical kernel and cokernel towers.  This is the category-theoretic owner;
module torsion submodules and quotient modules are concrete views of these objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w u' v'

namespace CategoryTheory.Linear.PrincipalPower

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The endomorphism of `M` given by the `n`th power of a scalar. -/
@[stacks 0H3A "categorical principal-power endomorphism"]
abbrev smulPow (f : R) (M : C) (n : ℕ) : M ⟶ M :=
  (f ^ n) • 𝟙 M

/-- The kernel of multiplication by `f^(n+1)`. -/
@[stacks 0H3A "categorical principal-power kernel stage"]
abbrev kernelStage [HasKernels C] (f : R) (M : C) (n : ℕ) : C :=
  kernel (smulPow f M (n + 1))

/- The kernel tower is indexed from `0`, while source-style rows start at the positive stage `1`.
These accessors expose the canonical map from the first kernel stage to every later stage. -/

/-- The cokernel of multiplication by `f^(n+1)`. -/
@[stacks 0H3A "categorical principal-power quotient stage"]
abbrev quotientStage [HasCokernels C] (f : R) (M : C) (n : ℕ) : C :=
  cokernel (smulPow f M (n + 1))

/- The quotient tower is indexed from `0`, whereas source-style principal torsion towers start at
`1`.  These maps expose the canonical arrow from `Q 0` to `Q n` without introducing a second
shifted tower. -/

/-- The canonical short complex presenting the quotient by `f^(n+1)`. -/
@[stacks 0H3A "categorical principal-power quotient row"]
abbrev row [HasCokernels C] (f : R) (M : C) (n : ℕ) : ShortComplex C :=
  ShortComplex.mk
    (smulPow f M (n + 1))
    (cokernel.π (smulPow f M (n + 1)))
    (cokernel.condition (smulPow f M (n + 1)))

/-- Multiplication by `f` on `M` is epimorphic. -/
@[stacks 0H3A "categorical principal-power divisibility predicate"]
abbrev IsDivisible (f : R) (M : C) : Prop :=
  Epi (f • 𝟙 M)

/-- Multiplication by `f` on `M` is monomorphic. -/
@[stacks 0H3A "categorical principal-power torsion-free predicate"]
abbrev IsTorsionFree (f : R) (M : C) : Prop :=
  Mono (f • 𝟙 M)

/- The standard Tate-object notation is owner-scoped because several unrelated Tate
constructions coexist in large developments. -/
scoped[PrincipalPower] notation:max "T[" f "]" M:max =>
  CategoryTheory.Linear.PrincipalPower.tateObject f M

end CategoryTheory.Linear.PrincipalPower
