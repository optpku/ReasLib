/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.OverRing
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction

/-!
# Integer translation on the affine line

The additive integers act on the affine line by translations, inducing automorphisms of
its generic residue field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineTranslation

/-- The acting group, represented as a universe-small multiplicative lift of the integers. -/
abbrev group : Type u := Multiplicative (ULift.{u} ℤ)

/-- Recover an ordinary integer from an element of the acting group. -/
def toInt (n : group) : ℤ := n.toAdd.down

/-- The inclusion of ordinary integers into the acting group. -/
def ofInt (n : ℤ) : group := Multiplicative.ofAdd (ULift.up n)

/-- The two explicit presentations of an integer agree. -/
theorem toInt_ofInt (n : ℤ) : toInt (ofInt n) = n := by rfl

/-- The inclusion of an integer recovers the original acting-group element. -/
theorem ofInt_toInt (n : group) : ofInt (toInt n) = n := by
  cases n
  rfl

/-- The zero integer represents the identity of the acting group. -/
theorem ofInt_zero : ofInt 0 = 1 := by rfl

/-- The canonical affine line over a characteristic-zero field is integral. -/
instance instIsIntegral_cover (k : Type u) [Field k] [CharZero k] :
    IsIntegral (AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.cover k).left :=
  inferInstanceAs (IsIntegral ((Scheme.affineSpaceOfRing 1 k)))

end AlgebraicGeometry.AlgebraicSpace.AffineLineTranslation
