/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated

@[expose] public section

/-!
# Finite purely inseparable lifts

This module owns the reusable field-theoretic square in which both vertical
extensions are finite purely inseparable, together with the refinement whose
lifted top extension is separably generated.  Both notions are independent of
the construction used to produce them.

@stack 04KM
-/

universe u v w x y z

namespace FieldExtension
namespace PurelyInseparable

/-- A commutative square of field extensions whose two vertical edges are finite purely
inseparable extensions. -/
@[stacks 04KM "finite purely inseparable square"]
class Square
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (k' : Type w) [Field k'] [Algebra k k']
    (K' : Type x) [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] : Prop where
  /-- The top vertical extension is finite dimensional. -/
  finiteDimensionalTop : FiniteDimensional K K'
  /-- The top vertical extension is purely inseparable. -/
  purelyInseparableTop : IsPurelyInseparable K K'
  /-- The base vertical extension is finite dimensional. -/
  finiteDimensionalBase : FiniteDimensional k k'
  /-- The base vertical extension is purely inseparable. -/
  purelyInseparableBase : IsPurelyInseparable k k'

namespace Square

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {k' : Type w} [Field k'] [Algebra k k']
variable {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
variable [IsScalarTower k K K'] [IsScalarTower k k' K']

end

end Square

/-- A finite purely inseparable square whose lifted top extension is separably generated over
the lifted base. -/
@[stacks 04KM "finite purely inseparable lift"]
class Lift
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (k' : Type w) [Field k'] [Algebra k k']
    (K' : Type x) [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] extends Square k K k' K' where
  /-- The lifted top extension is separably generated over the lifted base. -/
  separablyGeneratedTop : Algebra.IsSeparablyGenerated k' K'

namespace Lift

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {k' : Type w} [Field k'] [Algebra k k']
variable {K' : Type x} [Field K'] [Algebra k K'] [Algebra K K'] [Algebra k' K']
variable [IsScalarTower k K K'] [IsScalarTower k k' K']

end

section

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end

end Lift

end PurelyInseparable
end FieldExtension
