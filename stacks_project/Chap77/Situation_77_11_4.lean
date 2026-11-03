/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flattening.InDimensions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.LocalGeneration
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable  [LocallyOfFiniteType f]  
variable (n : ℕ) (T : SchemeOver Y)

/- Situation 77.11.4: for a locally finite type morphism of algebraic spaces and a
finite-type quasi-coherent module, base change defines a subterminal contravariant
functor on schemes over `Y`, recording where the pullback is flat over the new base
in dimensions at least `n`. -/

#check
  (Modules.baseChangeSpace f T.hom : AlgebraicSpace S)

#check
  (Modules.baseChangeProj f T.hom : Modules.baseChangeSpace f T.hom ⟶ X)

#check
  (Limits.pullback.snd f T.hom : Modules.baseChangeSpace f T.hom ⟶ ofOver T.left)

