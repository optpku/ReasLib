/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Galois.Notation
public import ReasLib.FieldTheory.TensorProduct.Branch
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAction
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.IntegralClosure
public import ReasLib.RingTheory.Invariant.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Galois actions on reduced tensor base changes

The right-factor action on `L ⊗[K] K₁` descends through the nilradical.  For a finite normal
extension `K₁ / K`, the induced action on the integral closure over a DVR is transitive on maximal
ideals.

@stack 09EU
-/

@[expose] public section

open Ideal
open scoped Algebra.TensorProduct.RightAction Pointwise TensorProduct

universe u v w x y

noncomputable section

namespace FieldExtension.TensorProduct.RightGalois

-- Proof strategy: unfold ideal stability; each group element acts by the right-factor tensor ring
-- automorphism, so applying it to a nilpotence equation preserves the same vanishing power and
-- hence membership in the nilradical.

-- Proof strategy: use quotient induction on the reduced tensor element; rewrite the quotient
-- action with `Ideal.Quotient.smul_mk`, and use that the right-factor action fixes the left tensor
-- embedding of `L`, hence commutes with every scalar coming from `B`.

end FieldExtension.TensorProduct.RightGalois

namespace DVR.Field.BaseChange.Galois

variable {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Field K] [Field L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [Field K1] [Algebra K K1]
variable [FiniteDimensional K K1] [Normal K K1]

local notation "G" => Gal(K1 / K)
local notation "T" => FieldExtension.TensorProduct.baseChange K L K1
local notation "L₁" => FieldExtension.TensorProduct.reduced K L K1
local notation "B₁" => integralClosure B L₁

-- Proof strategy: argue by contradiction and use the invariant-quotient conjugacy theorem to
-- produce a fixed element lying in `m` but not `m'`.  Descend a positive power of that element
-- through the fixed field `K1 ^ G = K` to an element of the base DVR `B`; both maximal ideals
-- contract to `maximalIdeal B`, contradicting the separating memberships.

end DVR.Field.BaseChange.Galois
