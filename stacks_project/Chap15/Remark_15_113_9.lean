/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.FixedField
public import ReasLib.FieldTheory.Galois.IntegralClosure.Etale
public import ReasLib.FieldTheory.Galois.IntegralClosure.FixedPoints.Ramification
public import ReasLib.RingTheory.Invariant.FixedPoints.Prime
public import ReasLib.RingTheory.Invariant.ResidueField.Decomposition
import StacksCheckRecall

@[expose] public section

/-!
# The ramification tower at a maximal ideal

@stack 0BU6

`Remark 15.113.9` records the fixed fields, fixed subalgebras, contracted ideals, and residue
fields associated to the tower `P ≤ I ≤ D` of wild inertia, inertia, and decomposition groups.
-/

open scoped Pointwise
open Ideal IsLocalRing Algebra IntermediateField
open integralClosure.FixedPoints.Ramification.Wild

universe u v w

noncomputable section

section

namespace Remark_15_113_9

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L]

local notation "G" => Gal(L / K)
local notation "B" => integralClosure A L
local notation "p" => maximalIdeal A
local notation "κA" => Ideal.ResidueField p

variable (m : Ideal (integralClosure A L)) [m.IsMaximal]

-- Source compatibility note: the displayed Stacks diagram uses the
-- conventional names `P`, `I`, `D`, and their fixed objects; the underlying reusable API remains
-- `Ideal`, `FixedPoints`, `IntermediateField`, and `Ideal.under`.
/- The following notation is source-facing only: it records the displayed tower `P ≤ I ≤ D` and
its fixed objects.  The underlying groups, subalgebras, fields, and contractions remain canonical
`Ideal`, `FixedPoints`, `IntermediateField`, and `Ideal.under` objects. -/
local notation "D" => MulAction.stabilizer G m
local notation "I" => m.inertia G
local notation "P" => m.wildInertia G
local notation "I_t" => m.tameInertia G

local notation "B[D]" => FixedPoints.subalgebra A B D
local notation "B[I]" => FixedPoints.subalgebra A B I
local notation "B[P]" => FixedPoints.subalgebra A B P

local notation "L[D]" => IntermediateField.fixedField D
local notation "L[I]" => IntermediateField.fixedField I
local notation "L[P]" => IntermediateField.fixedField P

local notation "mD" => m.under B[D]
local notation "mI" => m.under B[I]
local notation "mP" => m.under B[P]

local notation "κD" => Ideal.ResidueField mD
local notation "κI" => Ideal.ResidueField mI
local notation "κP" => Ideal.ResidueField mP

/- The contraction statements are recalled through the canonical `LiesOver` API.  This keeps the
source-facing tower readable while making the reusable owner independent of this chapter. -/
/- Remark 15.113.9 (setup): the decomposition contraction lies over the base branch. -/

/- Remark 15.113.9 (setup): the wild-inertia contraction lies over the base branch. -/

/- Remark 15.113.9 (1): the fixed-field extension `L^I / L^D` is Galois. -/

/- Remark 15.113.9 (1): restriction identifies `D / I` with `Gal(L^I / L^D)`. -/

/- Remark 15.113.9 (2): the fixed-field extension `L^P / L^I` is Galois. -/

/- Remark 15.113.9 (2): restriction identifies `I / P = I_t` with `Gal(L^P / L^I)`. -/

/- Remark 15.113.9 (3): the fixed-field extension `L^P / L^D` is Galois. -/

/- Remark 15.113.9 (3): restriction identifies `D / P` with `Gal(L^P / L^D)`. -/

/- Remark 15.113.9 (4): `m^I` is the unique prime of `B^I` above `m^D`. -/

/- Remark 15.113.9 (5): `m^P` is the unique prime of `B^P` above `m^I`. -/

/- Remark 15.113.9 (6): `m` is the unique prime of `B` lying over `m^P`. -/

/- Remark 15.113.9 (7): `m^P` is the unique prime of `B^P` above `m^D`. -/

/- Remark 15.113.9 (8): `m` is the unique prime of `B` lying over `m^I`. -/

/- Remark 15.113.9 (9): `m` is the unique prime of `B` lying over `m^D`. -/

/- Remark 15.113.9 (10): `A → B^D` is etale at `m^D`. -/

/- Remark 15.113.9 (10): the base/decomposition residue-field map is bijective. -/

/- Remark 15.113.9 (11): `B^D → B^I` is etale at `m^I`. -/

/- Remark 15.113.9 (11): the residue-field extension `κ(m^I) / κ(m^D)` is Galois. -/

/- Remark 15.113.9 (11): the residue-field Galois group is `D / I`. -/

/- Remark 15.113.9 (12): `A → B^I` is etale at `m^I`. -/

/- Remark 15.113.9 (13): the ramification index of `B^I ⊂ B^P` is `|I_t|`. -/

/- Remark 15.113.9 (13): the residue-field map `κ(m^I) → κ(m^P)` is bijective. -/

/- Remark 15.113.9 (13): the tame ramification index is prime to the residue characteristic. -/

/- Remark 15.113.9 (14): the ramification index of `B^D ⊂ B^P` is `|I_t|`. -/

/- Remark 15.113.9 (14): the residue-field extension `κ(m^P) / κ(m^D)` is separable. -/

/- Remark 15.113.9 (14): the tame ramification index is prime to the residue characteristic. -/

/- Remark 15.113.9 (15): the ramification index of `A ⊂ B^P` is `|I_t|`. -/

/- Remark 15.113.9 (15): the residue-field extension `κ(m^P) / κ(A)` is separable. -/

/- Remark 15.113.9 (15): the tame ramification index is prime to the residue characteristic. -/

end Remark_15_113_9

end
