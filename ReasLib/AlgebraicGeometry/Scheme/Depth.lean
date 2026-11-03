/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth

/-!
# Depth and Serre conditions for locally Noetherian schemes

This leaf owns the structure-sheaf specialization of the coherent scheme-module
depth API. The direct stalk formulas remain available for source-facing uses,
while the comparison lemmas connect them to the module-level predicates.
-/

@[expose] public section

open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- A locally Noetherian scheme has depth `k` at `x` when the local ring at `x` has depth `k`
as a module over itself. -/
abbrev hasDepthAt (x : X) (k : ℕ) : Prop :=
  moduleDepth (X.presheaf.stalk x) (X.presheaf.stalk x) = k

/-- A locally Noetherian scheme satisfies `(S_k)` when every local ring has the required depth
lower bound. -/
abbrev satisfiesSerreConditionS (k : ℕ) : Prop :=
  ∀ x : X,
    WithBot.some (moduleDepth (X.presheaf.stalk x) (X.presheaf.stalk x) : ℕ∞) ≥
      min (k : WithBot ℕ∞) (Module.supportDim (X.presheaf.stalk x) (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
