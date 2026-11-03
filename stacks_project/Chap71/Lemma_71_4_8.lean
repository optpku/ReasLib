/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedPoints.Relative.BaseChange.Algebraic

/-!
# Lemma 71.4.8

Relative associated points of a quasi-coherent module on an algebraic space
are compatible with cartesian base change when the original morphism is
locally of finite type and the base change has residue-field transcendence
degree zero (in particular, when it is locally quasi-finite): the relative
assassin after pullback equals the preimage of the original relative assassin.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 71.4.8: for a cartesian square of algebraic spaces, a locally finite
   type morphism, and a quasi-coherent module, residue-field transcendence
   degree zero for the base change gives equality of the relative assassin
   after pullback with the inverse image of the original relative assassin. -/

