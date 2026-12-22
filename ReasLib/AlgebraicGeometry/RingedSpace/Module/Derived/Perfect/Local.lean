/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocalModel

@[expose] public section

/-!
# Open-cover criteria for perfect derived modules

This leaf expresses perfectness through canonical restriction functors and strictly perfect local
models.  The cover constructors accept arbitrary index universes; witness extractors return the
canonical universe of the space.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex

namespace Perfect

/-- `ModelOn E U` means that the restriction of `E` to `U` admits a strictly perfect
quasi-isomorphic model. -/
abbrev ModelOn
    (E : _root_.CochainComplex (Modules X) ℤ) (U : Opens X.carrier) : Prop :=
  _root_.AlgebraicGeometry.RingedSpace.CochainComplex.HasStrictlyPerfectModel
    ((moduleRestrictionComplexToOpen X U).obj E)

end Perfect

end CochainComplex

namespace ModuleDerived

namespace Perfect

end Perfect

end ModuleDerived

end AlgebraicGeometry.RingedSpace
