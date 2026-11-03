/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.RigSurjective
import StacksCheckRecall

/-!
# Rig-surjectivity versus special-fiber faithful flatness

If `A` is Noetherian and `I`-adically complete, `B` is an `I`-adically complete
`A`-algebra, the `I`-torsion in `A` vanishes, and each truncation
`A ⧸ I ^ n →+* B ⧸ I ^ n B` is of finite type and flat, then the induced morphism
of formal spectra `Spf(B) ⟶ Spf(A)` is rig-surjective if and only if the special
fiber `A ⧸ I →+* B ⧸ IB` is faithfully flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicSpace FormalAlgebraicSpace AffineFormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigSurjective

/- Lemma 88.21.10: Let `A` be a Noetherian ring complete with respect to an
ideal `I`. Let `B` be an `I`-adically complete `A`-algebra. Assume that the
`I`-torsion in `A` is `0`, equivalently `I.powerTorsion A 1 = ⊥`, and that
`A ⧸ I ^ n →+* B ⧸ I ^ n B` is of finite type and flat for all `n`. Then
`Spf(B) ⟶ Spf(A)`, encoded as `spfAdicCompletionMap B hA I`, is rig-surjective
if and only if `A ⧸ I →+* B ⧸ IB` is faithfully flat. -/

end AlgebraicGeometry.FormalAlgebraicSpace.RigSurjective
