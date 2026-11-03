/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.BaseChange.IsomorphismFunctor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {ℱ 𝒢 : X.Modules} [ℱ.IsQuasicoherent] [𝒢.IsQuasicoherent]
variable (u : ℱ ⟶ 𝒢) (T : Over S)

/- Situation 38.20.1: the base changes on which `u` is an isomorphism define a
subterminal contravariant functor on schemes over `S`. -/

#check
  (AlgebraicGeometry.Scheme.Modules.baseChangeMap f T.hom u :
    AlgebraicGeometry.Scheme.Modules.baseChangeModule f T.hom ℱ ⟶
      AlgebraicGeometry.Scheme.Modules.baseChangeModule f T.hom 𝒢)

#check (Mono (AlgebraicGeometry.Scheme.Modules.baseChangeMap f T.hom u) : Prop)

#check (Epi (AlgebraicGeometry.Scheme.Modules.baseChangeMap f T.hom u) : Prop)

#check (AlgebraicGeometry.Scheme.Modules.baseChangeMap f T.hom u = 0 : Prop)
