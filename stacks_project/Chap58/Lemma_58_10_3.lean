/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.PuncturedSpectrum
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 58.10.3: if `X` is a scheme whose underlying topological space is
Noetherian, `U ⊂ X` is a dense open, and the punctured spectrum of every
strict henselization of `𝒪_{X, x}` is connected for `x ∉ U`, then the
restriction functor `finiteEtaleBaseChange U.ι : FiniteEtale X ⥤ FiniteEtale U`
is fully faithful. -/

end AlgebraicGeometry.Scheme
