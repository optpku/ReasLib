/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Comparison
import StacksCheckRecall

/-!
# Independence of infinitesimal automorphisms from the choice of pushforward

For a category cofibered in groupoids over `C_Λ`, the group
`infinitesimalAutomorphismsAt p x0 x0' φ` attached to a dual-number pushforward of `x0`
is independent of that pushforward up to the canonical `MulEquiv` of any two
pushforwards, and is functorial in residue-fibre isomorphisms. In particular
`Aut x0` acts by conjugation through `fiberAutHom`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat
open Functor Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

/- Remark 90.19.3 (1) -/

/- Remark 90.19.3 (2) -/

/- Remark 90.19.3 (3) -/

end CategoryTheory.Functor
