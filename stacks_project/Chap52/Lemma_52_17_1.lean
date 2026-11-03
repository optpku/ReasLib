/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.PowerTorsion
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/- Lemma 52.17.1 (1): if a morphism of coherent formal modules on `S.U` has
stagewise kernel and cokernel uniformly annihilated by a power of `S.I`, then its
source extends to `S.X` if and only if its target does. -/

/- Lemma 52.17.1 (2): under the same ideal-power kernel-and-cokernel hypothesis,
the source coherent formal module on `S.U` is the completion of a coherent
`𝒪_{S.U}`-module if and only if the target is. -/

end AlgebraicGeometry.AffineAlgebraizationSetup
