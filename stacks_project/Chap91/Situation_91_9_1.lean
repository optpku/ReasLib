/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening
import StacksCheckRecall

open CategoryTheory

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w

namespace RingedSite.ToposHom.Thickening

/- Situation 91.9.1
(1): a morphism of thickenings of ringed topoi `(f, f')` is a commutative diagram of ringed
topoi whose horizontal arrows are thickenings. -/

/- Situation 91.9.1
(2): set ℐ = Ker(i^♯) ⊂ 𝒪' and 𝒥 = Ker(t^♯) ⊂ 𝒪_{B'}.
Then `(f')^♯` induces the 𝒪'-module map `(f')^* 𝒥 ⟶ ℐ`. -/

/- Situation 91.9.1
(3): if i and t are first-order thickenings, then `(f')^* 𝒥 = f^* 𝒥` and the map above
becomes an 𝒪-module map `f^* 𝒥 ⟶ ℐ`. -/

end RingedSite.ToposHom.Thickening
