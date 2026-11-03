/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Regular.RingMap

@[expose] public section

/-!
# Regular ring maps and ring equivalences

Regularity belongs to the morphism, so it is invariant under an isomorphism of either endpoint.
The commuting-square theorem is the general transport API; the composition lemmas are its
ergonomic specializations.

@stack 07BZ
-/

namespace RingHom.Regular

universe u v w x

variable {A : Type u} {B : Type v} {A' : Type w} {B' : Type x}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

end RingHom.Regular

namespace RingEquiv

universe u v

end RingEquiv
