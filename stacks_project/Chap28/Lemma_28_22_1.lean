/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {U X : Scheme.{u}}

/- Lemma 28.22.1 (1): for a quasi-compact open immersion `j : U ⟶ X`, every quasi-coherent
module on `U` extends to a quasi-coherent module on `X`. -/

/- Lemma 28.22.1 (2): a quasi-coherent subobject of the restriction of a quasi-coherent module
along a quasi-compact open immersion extends compatibly to a quasi-coherent subobject. -/

/- Lemma 28.22.1 (3): a morphism from a quasi-coherent module on `U` to the restriction of a
quasi-coherent module on `X` extends compatibly along a quasi-compact open immersion. -/

end AlgebraicGeometry.Scheme.Modules
