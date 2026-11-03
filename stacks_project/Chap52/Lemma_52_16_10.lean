/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.FiniteSectionImages
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Lemma 52.16.10 (1): write `M = sectionsLimit S F`. If the global-section
system of a coherent formal module on `S.U` is Mittag-Leffler, the limit topology
on `M` is its `S.I`-adic topology, and the image of every canonical projection
`M ⟶ H⁰(S.U, Fₙ)` is a finite `A`-module, then `F` canonically extends to `S.X`. -/

/- Lemma 52.16.10 (2): under the same hypotheses, if `A` is `S.I`-adically
complete, then `F` lies in the essential image of completion from coherent
`𝒪_{S.U}`-modules. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
