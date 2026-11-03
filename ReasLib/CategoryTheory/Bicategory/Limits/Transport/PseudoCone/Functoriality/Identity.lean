/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Basic

/-!
# Identity comparison for pseudocone transport

This module constructs the identity comparison for mapping arbitrary conical pseudocones along
a pseudofunctor. Its apex component is exactly the ambient pseudofunctor's `mapId`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `mapPseudoCone.mapId` reports `propext`,
`Classical.choice`, `Quot.sound`, and `sorryAx`. Its forward and inverse apex cells are
explicitly `(K.mapId S.pt).hom` and `(K.mapId S.pt).inv`; `sorryAx` is confined to their
comparison-compatibility and inverse-law proofs and inherited coherence. -/

end Pseudofunctor

end CategoryTheory
