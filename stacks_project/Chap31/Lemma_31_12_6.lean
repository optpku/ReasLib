/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Pullback

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}
variable [IsIntegral X] [IsIntegral Y]
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable (f : X ⟶ Y) [Flat f]
variable (G : Y.Modules) [G.IsCoherent] 

/- Lemma 31.12.6 (1): for a flat morphism `f : X ⟶ Y` of integral locally Noetherian
schemes and a coherent reflexive module sheaf `G` on `Y`, `(pullback f).obj G` is coherent. -/

/- Lemma 31.12.6 (2): for a flat morphism `f : X ⟶ Y` of integral locally Noetherian
schemes and a coherent reflexive module sheaf `G` on `Y`, `(pullback f).obj G` is reflexive. -/

end AlgebraicGeometry.Scheme.Modules
