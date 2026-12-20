/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import ReasLib.Topology.Algebra.OpenNormalSubgroup

/-!
# Maximal prime-to-`p` quotients of profinite groups

For a profinite group `G` and a natural number `p`, restrict the finite quotient diagram of
`G` to the open normal subgroups `N` for which the order of `G ⧸ N` is coprime to `p`.
The maximal prime-to-`p` quotient is the inverse limit of this restricted diagram in
`ProfiniteGrp`. The file also defines the canonical projection to each of its finite quotients.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ProfiniteGrp

/-- Open normal subgroups whose finite quotients have order coprime to `p`. -/
def primeToPOpenNormal (G : ProfiniteGrp.{u}) (p : ℕ) :
    ObjectProperty (OpenNormalSubgroup G) :=
  fun N => p.Coprime (Nat.card (G ⧸ N.toSubgroup))

/-- The diagram of finite prime-to-`p` quotients of a profinite group, viewed in `ProfiniteGrp`. -/
def primeToPQuotientDiagram (G : ProfiniteGrp.{u}) (p : ℕ) :
    (primeToPOpenNormal G p).FullSubcategory ⥤ ProfiniteGrp.{u} :=
  (primeToPOpenNormal G p).ι ⋙ diagram G

/-- The maximal prime-to-`p` quotient of a profinite group. -/
abbrev primeToPQuotient (G : ProfiniteGrp.{u}) (p : ℕ) : ProfiniteGrp.{u} :=
  CategoryTheory.Limits.limit (primeToPQuotientDiagram G p)

/-- The canonical projection from the maximal prime-to-`p` quotient onto a coprime finite quotient. -/
def primeToPQuotient.π (G : ProfiniteGrp.{u}) (p : ℕ)
    (N : (primeToPOpenNormal G p).FullSubcategory) :
    primeToPQuotient G p ⟶ (primeToPQuotientDiagram G p).obj N :=
  CategoryTheory.Limits.limit.π (primeToPQuotientDiagram G p) N

end ProfiniteGrp
