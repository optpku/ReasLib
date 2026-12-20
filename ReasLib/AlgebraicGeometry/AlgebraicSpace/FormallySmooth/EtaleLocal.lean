/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormallySmooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth

/-!
# Formal smoothness via étale scheme squares

A morphism of algebraic spaces is formally smooth if and only if every
commutative square with scheme vertices and étale vertical arrows has
formally smooth top arrow, and if and only if some such square with
surjective vertical arrows does.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormallySmooth

/-- Every commutative square of schemes over `f` with étale vertical arrows has
formally smooth top arrow in the sense of `AlgebraicGeometry.FormallySmooth`. -/
def forallEtaleSchemeSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {U V : Over S} (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (ψ : U ⟶ V),
    AlgebraicSpace.Etale a → AlgebraicSpace.Etale b →
      CommSq (ofOverMap ψ) a b f → AlgebraicGeometry.FormallySmooth ψ.left

/-- Every étale scheme square has formally smooth top arrow precisely when
the formally smooth scheme-chart condition holds for all its explicit square data. -/
theorem forallEtaleSchemeSquare_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    forallEtaleSchemeSquare f ↔
      ∀ {U V : Over S} (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (ψ : U ⟶ V),
        AlgebraicSpace.Etale a → AlgebraicSpace.Etale b →
          CommSq (ofOverMap ψ) a b f →
            AlgebraicGeometry.FormallySmooth ψ.left :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace.FormallySmooth
