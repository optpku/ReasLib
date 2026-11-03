/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Strict
import StacksCheckRecall

open CategoryTheory
open RingedSite.ToposHom

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w

/- Definition 91.9.2: In Situation 91.9.1, a morphism of thickenings `(f, f')`
is strict when the comparison `(f')^* 𝒥 ⟶ ℐ` is a surjective map of
`𝒪'`-modules. -/

/- Surjectivity of `(f')^* 𝒥 ⟶ ℐ` is epimorphicity of `idealMap`. -/

