/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Pushforward
import StacksCheckRecall

/-!
# Lemma 27.4.7 compatibility entry point

The pushed-forward quasi-coherent algebra and its canonical morphism to an explicit
relative-spectrum model are owned by ReasLib.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped AlgebraicGeometry

/- The quasi-coherence assertion used to bundle the pushed-forward structure sheaf. -/

/- The bundled quasi-coherent algebra `f_* 𝒪_X`. -/

/- The underlying algebra of the pushed-forward quasi-coherent algebra. -/

/- Lemma 27.4.7: the canonical morphism from `X` to an explicit relative-spectrum model of
`f_* 𝒪_X`. -/

/- The canonical morphism lies over the base scheme. -/

/- The containment needed to restrict the canonical morphism over an open of the base. -/

/- On an affine open, the restricted canonical morphism is the canonical morphism to the
spectrum of sections. -/

/- On an affine open, some relative-spectrum identification carries the restricted canonical
morphism to the canonical morphism to the spectrum of sections. -/

