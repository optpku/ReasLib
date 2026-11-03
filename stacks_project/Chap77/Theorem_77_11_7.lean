/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flattening.InDimensions.Representation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 
variable [LocallyOfFiniteType f]  
variable [FinitePresentation f] 
variable (n : ℕ) 

/- Theorem 77.11.7 (1): In Situation 77.11.4, if `f` is of finite presentation,
`ℱ` is an `𝒪_X`-module of finite presentation, and `ℱ` is pure relative to `Y`,
then `F_n` is an algebraic space. -/

section

/- Theorem 77.11.7 (2): In Situation 77.11.4, if `f` is of finite presentation,
`ℱ` is an `𝒪_X`-module of finite presentation, and `ℱ` is pure relative to `Y`,
then `F_n ⟶ Y` is a monomorphism. -/

/- Theorem 77.11.7 (3): In Situation 77.11.4, if `f` is of finite presentation,
`ℱ` is an `𝒪_X`-module of finite presentation, and `ℱ` is pure relative to `Y`,
then `F_n ⟶ Y` is of finite presentation. -/

end
