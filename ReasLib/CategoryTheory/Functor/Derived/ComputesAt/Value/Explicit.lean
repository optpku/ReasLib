/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value

/-!
# Explicit Pointwise Derived-Value Comparisons

The canonical comparison at a computing object is usually exposed through a typeclass
argument.  This leaf provides the same data with an explicit computation witness, allowing
downstream APIs to pass named `ComputesAt` theorems directly without installing local instances.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]

namespace RightDerived.ComputesAt

/-- The canonical right-derived value comparison with its computation witness supplied
explicitly. -/
@[stacks 05SX "explicit right-derived value comparison"]
noncomputable def valueIsoOf (X : D) (hX : RightDerived.ComputesAt F S X) :
    F.obj X ≅ RightDerived.Value.obj F S X :=
  @valueIso D D' _ _ F S _ X hX

end RightDerived.ComputesAt

namespace LeftDerived.ComputesAt

/-- The canonical left-derived value comparison with its computation witness supplied
explicitly. -/
@[stacks 05SX "explicit left-derived value comparison"]
noncomputable def valueIsoOf (X : D) (hX : LeftDerived.ComputesAt F S X) :
    LeftDerived.Value.obj F S X ≅ F.obj X :=
  @valueIso D D' _ _ F S _ X hX

end LeftDerived.ComputesAt

end CategoryTheory.Functor
