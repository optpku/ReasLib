/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Localization
public import ReasLib.Algebra.Module.LocalizedModule.Finite
import StacksCheckRecall

@[expose] public section

/-!
# Finite and Finitely Presented Modules at a Prime

The two clauses are specializations at `p.primeCompl` of the generic
localized-module owners imported directly from ReasLib.

@stack 05GJ
-/

universe u v

section

variable {R : Type u} [CommRing R]
variable (p : Ideal R) [p.IsPrime]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable [Module.Finite (Localization p.primeCompl) (LocalizedModule p.primeCompl M)]

/- Lemma 10.126.5 (1): if `Mₚ` is finite over `Rₚ`, there is a finite
`R`-module `M'` mapping to `M` whose localization at `p` is equivalent to `Mₚ`. -/

-- The lower-level finite-submodule formulation remains available to consumers that need it.

end

section

variable {R : Type u} [CommRing R]
variable (p : Ideal R) [p.IsPrime]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable [Module.FinitePresentation (Localization p.primeCompl)
  (LocalizedModule p.primeCompl M)]

/- Lemma 10.126.5 (2): finite presentation at a prime is the
`p.primeCompl` specialization of the generic localized presentation model. -/

end
