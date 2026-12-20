/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Geometrically Regular Field Algebras

This module owns the field-algebra predicate defined by regularity after finite purely
inseparable base change.
-/

open scoped TensorProduct

namespace Algebra

universe u v w

/-- A commutative `k`-algebra is geometrically regular when every finite purely inseparable
field extension of `k` gives a regular tensor base-change ring. -/
@[stacks 0382]
class IsGeometricallyRegular (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] : Prop where
  /-- Regularity after a finite purely inseparable field extension of the base. -/
  isRegularRing_baseChange (K : Type (max u v)) [Field K] [Algebra k K]
      [FiniteDimensional k K] [IsPurelyInseparable k K] :
    IsRegularRing (K ⊗[k] A)

attribute [instance] IsGeometricallyRegular.isRegularRing_baseChange

namespace IsGeometricallyRegular

end IsGeometricallyRegular

end Algebra
