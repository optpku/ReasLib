/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport

/-!
# Scheme-theoretic support of a module on an algebraic space

A closed immersion is a scheme-theoretic support when it carries a
quasi-coherent pushforward model and is least among such closed immersions.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

#check (AlgebraicGeometry.AlgebraicSpace.ofOverClosedSubscheme :
  ∀ {S : Scheme.{u}} (U : Over S)
    (I : U.left.IdealSheafData),
    AlgebraicSpace S)

#check (AlgebraicGeometry.AlgebraicSpace.ofOverClosedSubschemeι :
  ∀ {S : Scheme.{u}} (U : Over S)
    (I : U.left.IdealSheafData),
    ofOverClosedSubscheme U I ⟶ ofOver U)

#check (AlgebraicGeometry.AlgebraicSpace.ofOverClosedSubscheme_spec :
  ∀ {S : Scheme.{u}} (U : Over S)
    (I : U.left.IdealSheafData),
    ofOverClosedSubscheme U I = ofOver (Over.mk (I.subschemeι ≫ U.hom)) ∧
      ofOverClosedSubschemeι U I = ofOverMap (Over.homMk I.subschemeι rfl))

