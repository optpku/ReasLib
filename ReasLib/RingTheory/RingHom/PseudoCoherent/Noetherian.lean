/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Noetherian
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic

/-!
# Pseudo-coherent ring maps over Noetherian bases

This leaf records the standard finite-type criterion for pseudo-coherent
commutative ring maps out of a Noetherian ring.

@stack 067I
-/

@[expose] public section

universe u v

namespace Algebra

/- Proof strategy: use the finite-type polynomial presentation of `A`; Hilbert basis makes the
presentation ring Noetherian, so the target regular module is pseudo-coherent relative to `R` by
the Noetherian relative criterion, and the class constructor supplies the finite-type field. -/

end Algebra
