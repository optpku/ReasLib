/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The structure presheaf of an algebraic space

The structure presheaf on the small étale site of an algebraic space assigns to each
étale chart the ring of global sections of its underlying scheme. A morphism of
charts induces a restriction homomorphism by pullback of global sections.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

/-- The structure presheaf on étale charts assigns the ring of global sections of each
underlying scheme. -/
def structurePresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (site X)ᵒᵖ ⥤ RingCat.{u} :=
  (toScheme X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
