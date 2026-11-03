/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.InDimensions
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory

universe u

variable {S : Scheme.{u}} {X Y Y' : AlgebraicSpace S}
variable (f : X ⟶ Y)  (n : ℕ)
variable [LocallyOfFiniteType f]  
variable (g : Y' ⟶ Y)

/- Lemma 77.11.2 (1): there is a commutative square of schemes with surjective
étale vertical arrows such that φ*ℱ is flat over V in dimensions ≥ n. -/

/- Lemma 77.11.2 (2): for every commutative square of schemes with étale vertical
arrows, φ*ℱ is flat over V in dimensions ≥ n. -/

/- Lemma 77.11.2 (3): every point where relative flatness fails has
residue-field transcendence degree less than n over its image. -/

/- Lemma 77.11.2: the equivalent conditions remain true after any base change
Y' ⟶ Y. -/

