/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import ReasLib.RingTheory.LocalRing.Finite
import StacksCheckRecall

/-!
# Norms and orders of vanishing in finite extensions

@stack 02MJ

The local order and determinant primitives are canonical library owners.  This
file keeps only the finite-extension weighted-sum view used by the source.
-/

@[expose] public section

open scoped BigOperators nonZeroDivisors
open IsLocalRing

noncomputable section

universe u v

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
variable [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
variable [Module.Finite A B]
variable [Algebra (FractionRing A) (FractionRing B)]
variable [IsScalarTower A (FractionRing A) (FractionRing B)]

-- Local declaration justification (source-local instances): these FractionRing
-- lifts pin the finite-extension tower used by the source statement; they are
-- not canonical global instances for arbitrary fraction-field maps.
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

-- Local declaration justification (source-local notation): `κA` abbreviates
-- the base residue field in the weighted sum and is not a new public object.
local notation "κA" => Ideal.ResidueField (maximalIdeal A)

-- Local declaration justification (source-local instance): the residue-field
-- algebra is selected from the displayed lying-over pair for each `m`.

/-! A finite extension has only finitely many maximal ideals; this is a
canonical ReasLib owner and is recalled here rather than re-proved. -/

end

end
