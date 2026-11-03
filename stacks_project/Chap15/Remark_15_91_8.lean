/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Flat

import StacksCheckRecall

/-!
# Flat principal-adic completion and glueing

The finite torsion comparison and the resulting Beauville-Laszlo glueing-pair statements are
owned by `ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Flat`.

@stack 0BNT
-/

universe u

open LocalizedModule.Away.BeauvilleLaszlo

section

variable {R : Type u} [CommRing R]
variable (f : R) (n : ℕ+)
variable (hflat : (algebraMap R (principalAdicCompletion f)).Flat)

-- Remark 15.91.8 (1): flat completion preserves every positive finite torsion stage.

-- Remark 15.91.8 (2): flat completion therefore gives a glueing pair.

section

variable [IsNoetherianRing R]

-- Remark 15.91.8 (3): the finite-stage comparison applies in the Noetherian case.

-- Remark 15.91.8 (4): in particular, every Noetherian ring gives this glueing pair.

end

end
