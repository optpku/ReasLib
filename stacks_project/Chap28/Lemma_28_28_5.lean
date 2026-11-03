/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.TwistedGlobalSections.QuasiCompact
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 28.28.5 (1): if `Proj 𝒜` is quasi-compact and `F` is quasi-coherent, the
canonical counit from the sheaf associated to
`⨁ n : ℤ, Γ(F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 n, ⊤)` to `F` is an isomorphism. -/

/- Lemma 28.28.5 (2): if the degree-one projective standard opens cover `Proj 𝒜`, the
map induced by the canonical counit on every degree-`n` twisted-global-sections component is
the identity. -/

