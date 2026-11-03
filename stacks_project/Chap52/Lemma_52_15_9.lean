/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.AssociatedPoints
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Opens

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

/- Lemma 52.15.9: let `I ⊆ 𝔞` be ideals of a Noetherian ring `A`, let
`U = Spec(A) ∖ V(𝔞)`, and let `F` and `G` be coherent modules on an open
neighborhood `V` of `U ∩ V(I)`. If `A` is `I`-adically complete, admits a
dualizing complex, and the closure of each associated point of `F` satisfies the
stated dimension bound along `V(𝔞)`, then the canonical germ-of-morphisms
comparison is bijective. Sections of `internalHom G.obj F.obj` over refinements of
`V` canonically represent the source morphisms, while its completion-side limit is
the established canonical view of morphisms from the completion of `G` to that of
`F`. -/

end AlgebraicGeometry.AffineAlgebraizationSetup
