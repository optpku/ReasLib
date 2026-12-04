/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.Algebra.Module.Length

/-!
# Module length and the associated graded pieces

This module re-exports the associated graded ring and the graded pieces
`IⁿM/Iⁿ⁺¹M` of the `I`-adic filtration. It also re-exports module length
and its natural-valued form for Noetherian Artinian modules. The lengths of
the graded pieces give the successive terms of the Hilbert–Samuel function
in its graded form.
-/

@[expose] public section

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.HilbertSamuel
