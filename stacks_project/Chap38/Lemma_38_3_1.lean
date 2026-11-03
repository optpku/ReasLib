/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.FiberSubscheme
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
  (f : X ⟶ S) [Scheme.Hom.FiniteType f] (ℱ : X.Modules) [ℱ.IsQuasicoherent]
  [ℱ.IsFiniteType] (x : X)

/- Lemma 38.3.1: for a finite-type morphism of affine schemes and a finite-type
quasicoherent module, there is a finitely presented closed subscheme whose fiber
over a chosen point is the support of the restricted module. -/

end AlgebraicGeometry.Scheme.Modules
