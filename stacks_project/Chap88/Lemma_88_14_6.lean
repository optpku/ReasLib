/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.RingTheory.Ideal.RigClosed.Image
import ReasLib.RingTheory.Ideal.RigClosed.Comap
import StacksCheckRecall

universe u v

open Ideal.IsRigClosed

/- Lemma 88.14.6: let `φ : A →+* B` be an adic, topologically finite type,
flat homomorphism of Noetherian adic rings, and let `p ⊂ A` be rig-closed.
The closed point of `A ⧸ p`, as a point of
`PrimeSpectrum (A ⧸ topologicalNilradical A)`, lies in the image of
`PrimeSpectrum.comap (φ.topologicalNilradicalQuotient _)` if and only if
there exists a rig-closed prime `q ⊂ B` with `q.comap φ = p`.
For every such `q`, the equality `q.comap φ = p` and `p.IsRigClosed`
supply the rig-closed contraction condition in the two criteria checked
below. These stronger criteria recover both final finiteness conclusions
without requiring flatness. -/

