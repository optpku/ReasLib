/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Cotangent.ProjectiveDimension
import StacksCheckRecall

@[expose] public section

/- Lemma 23.11.2 (tag `0FJR`): a complemented free rank-`r` summand of `I / I²` lifts to a
regular sequence in `I` whose cotangent classes generate the summand. -/
universe u

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {I : Ideal R} {r : ℕ}
variable {F : Submodule (R ⧸ I) I.Cotangent}
variable (hpd : CategoryTheory.projectiveDimension (ModuleCat.of R I) ≠ ⊤)
variable (hFcompl : IsComplemented F)
variable (hF : Nonempty (F ≃ₗ[R ⧸ I] (Fin r → R ⧸ I)))

end

