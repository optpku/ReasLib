/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

/-!
# Unibranch local rings

This leaf owns the reduction-normalization presentation of unibranch and
geometrically unibranch local rings.  It deliberately separates the concrete
reduction and normalization data from the Prop-valued local conditions.
-/

@[expose] public section

open Ideal IsLocalRing

universe u

noncomputable section

section

namespace Unibranch

/-- The reduction `A_red` of a commutative ring `A`. -/
@[stacks 0BPZ "reduction"]
abbrev reduction (A : Type u) [CommRing A] :=
  A ⧸ nilradical A

/-- The normalization of `Unibranch.reduction A` in its fraction field. -/
@[stacks 0BPZ "normalization of the reduction"]
abbrev normalization (A : Type u) [CommRing A] :=
  integralClosure (reduction A) (FractionRing (reduction A))

/-- Scoped notation for the reduction `A_red` of a commutative ring `A`. -/
scoped notation:max "(" R ")" "_red" => reduction R

/-- Scoped notation for the unibranch normalization `A'`. -/
scoped postfix:max "′" => normalization

end Unibranch

open scoped Unibranch

variable (A : Type u) [CommRing A]

/-- The unibranch normalization is canonically an `A`-algebra through the
reduction map. -/
@[stacks 0BPZ "algebra structure on the unibranch normalization", instance]
noncomputable instance : Algebra A A′ :=
  ((algebraMap (A)_red A′).comp (algebraMap A (A)_red)).toAlgebra

variable [IsLocalRing A]

namespace Unibranch

end Unibranch

/-- A local ring is unibranch when its reduction is a domain and its unibranch
normalization is local. -/
@[stacks 0BPZ "unibranch local rings"]
class IsUnibranch : Prop where
  /-- The reduction has one generic point. -/
  toIsDomain : IsDomain (A)_red
  /-- The normalization of the reduction is local. -/
  isLocalRing_normalization : IsLocalRing A′

end
