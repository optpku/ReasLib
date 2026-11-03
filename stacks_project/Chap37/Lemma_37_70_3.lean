/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace IsMPseudoCoherentOver

/- Lemma 37.70.3: for a locally finite type morphism `f : X ⟶ S` and an fppf cover
`𝒰` of `S`, a derived quasi-coherent complex `E` is relatively `m`-pseudo-coherent
over `S` if and only if its derived pullback to every base change along `𝒰` is
relatively `m`-pseudo-coherent over the corresponding member of the cover. -/

end IsMPseudoCoherentOver
end ModuleDerived
end Scheme
end AlgebraicGeometry
