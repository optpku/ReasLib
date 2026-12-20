/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-! # Free-quotient torsors of algebraic spaces -/

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- The graph of an action automorphism in the fibre product over its quotient. -/
def graphHom {W U : AlgebraicSpace S} {G : Type u} [Group G]
    (ρ : G →* Aut W) (q : W ⟶ U) (g : G) (h : (ρ g).asIso.hom ≫ q = q) :
    W ⟶ pullback q q :=
  pullback.lift ((ρ g).asIso.hom) (𝟙 W) (h.trans (Category.id_comp q).symm)

end AlgebraicGeometry.AlgebraicSpace
