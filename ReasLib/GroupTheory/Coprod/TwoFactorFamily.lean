/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.ULift

/-!
# Two factors in indexed free products and pushouts

`Monoid.CoprodI.twoFactorFamily` uses `Bool` to index two factors
in a common universe. The two lifted factors inherit their monoid or
group structures. Given homomorphisms from a common group to the two
factors, `twoFactorAmalgamatingMaps` lifts the targets to give the
corresponding indexed pushout diagram.
-/

@[expose] public section

universe u v

set_option autoImplicit false

namespace Monoid.CoprodI

/-- The Boolean-indexed carrier family for two factors in an indexed free product or
an amalgamating diagram. The universe lifts place both factors in `Type (max u v)`,
with `false` selecting the left factor `A` and `true` selecting the right factor `B`. -/
abbrev twoFactorFamily (A : Type u) (B : Type v) : Bool → Type (max u v) :=
  fun b ↦ cond b (ULift.{max u v} B) (ULift.{max u v} A)

/-- Each member of the two-factor family inherits the monoid structure of its lifted factor. -/
instance (priority := 50) twoFactorFamilyMonoid
    (A : Type u) (B : Type v) [Monoid A] [Monoid B] (b : Bool) :
    Monoid (twoFactorFamily A B b) := by
  cases b with
  | false => exact (ULift.monoid : Monoid (ULift.{max u v} A))
  | true => exact (ULift.monoid : Monoid (ULift.{max u v} B))

/-- Each member of the two-factor family inherits the group structure of its lifted factor,
with the inherited family monoid as its monoid parent. -/
instance twoFactorFamilyGroup
    (A : Type u) (B : Type v) [Group A] [Group B] (b : Bool) :
    Group (twoFactorFamily A B b) :=
  @Group.mk _ {
    toMonoid := twoFactorFamilyMonoid A B b
    inv := by
      cases b with
      | false => exact (ULift.group : Group (ULift.{max u v} A)).inv
      | true => exact (ULift.group : Group (ULift.{max u v} B)).inv
    div := by
      cases b with
      | false => exact (ULift.group : Group (ULift.{max u v} A)).div
      | true => exact (ULift.group : Group (ULift.{max u v} B)).div
    zpow := by
      cases b with
      | false => exact (ULift.group : Group (ULift.{max u v} A)).zpow
      | true => exact (ULift.group : Group (ULift.{max u v} B)).zpow
    div_eq_mul_inv := by
      cases b with
      | false =>
          exact @DivInvMonoid.div_eq_mul_inv _ (ULift.group : Group (ULift.{max u v} A)).toDivInvMonoid
      | true =>
          exact @DivInvMonoid.div_eq_mul_inv _ (ULift.group : Group (ULift.{max u v} B)).toDivInvMonoid
    zpow_zero' := by
      cases b with
      | false =>
          exact @DivInvMonoid.zpow_zero' _ (ULift.group : Group (ULift.{max u v} A)).toDivInvMonoid
      | true =>
          exact @DivInvMonoid.zpow_zero' _ (ULift.group : Group (ULift.{max u v} B)).toDivInvMonoid
    zpow_succ' := by
      cases b with
      | false =>
          exact @DivInvMonoid.zpow_succ' _ (ULift.group : Group (ULift.{max u v} A)).toDivInvMonoid
      | true =>
          exact @DivInvMonoid.zpow_succ' _ (ULift.group : Group (ULift.{max u v} B)).toDivInvMonoid
    zpow_neg' := by
      cases b with
      | false =>
          exact @DivInvMonoid.zpow_neg' _ (ULift.group : Group (ULift.{max u v} A)).toDivInvMonoid
      | true =>
          exact @DivInvMonoid.zpow_neg' _ (ULift.group : Group (ULift.{max u v} B)).toDivInvMonoid
  } (by
    cases b with
    | false =>
        exact @Group.inv_mul_cancel _ (ULift.group : Group (ULift.{max u v} A))
    | true =>
        exact @Group.inv_mul_cancel _ (ULift.group : Group (ULift.{max u v} B)))

universe w

/-- The canonical `Bool`-indexed pushout diagram for a two-factor amalgamated product with
amalgamating maps `φG : A →* G` and `φH : A →* H`. -/
abbrev twoFactorAmalgamatingMaps
    {A : Type u} {G : Type v} {H : Type w}
    [Group A] [Group G] [Group H]
    (φG : A →* G)
    (φH : A →* H) :
    (b : Bool) → A →* twoFactorFamily G H b
  | false => (MulEquiv.ulift.symm.toMonoidHom : G →* twoFactorFamily G H false).comp φG
  | true => (MulEquiv.ulift.symm.toMonoidHom : H →* twoFactorFamily G H true).comp φH

end Monoid.CoprodI
