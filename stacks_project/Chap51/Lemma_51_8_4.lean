/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import stacks_project.Chap51.Lemma_51_8_3
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.OpenImmersion
import StacksCheckRecall

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 51.8.4: let `X` be an integral locally Noetherian scheme and `U` a nonempty
open subscheme. If, at every `z ∉ U`, each associated prime `p` of the completion of
the local ring at `z` has `ringKrullDim (Ahat ⧸ p) ≥ 2`, then the pushforward of the
structure sheaf of `U` along `U.ι` is coherent. -/

end AlgebraicGeometry.Scheme.Modules
