/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing.Square

/-!
# Reverse kernel of a formal-glueing triple

Given modules `H` and `G` and an overlap morphism `φ`, the reverse module is the kernel of the
direct-sum comparison `j_* H ⊕ f_* G ⟶ (f ∘ j')_* (G|_V)` in `X.Modules`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing

namespace reverse

end reverse

section

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
variable (f : Y ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i]

end

end AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing
