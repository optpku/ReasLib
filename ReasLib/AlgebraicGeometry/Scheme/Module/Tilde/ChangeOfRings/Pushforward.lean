/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.GlobalSections
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward in affine change of rings

Pushforward along an affine spectrum map is compared with restriction of scalars.  The final
comparison reuses mathlib's canonical tilde equivalence; its current implementation packages
the inverse of the canonical counit with `asIso`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.tilde.ChangeOfRings.Pushforward

end AlgebraicGeometry.tilde.ChangeOfRings.Pushforward

section

variable (R : CommRingCat.{u})

end
