/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.ShortExact
import StacksCheckRecall

noncomputable section

universe u

set_option allowUnsafeReducibility true in
-- Local declaration justification (localized automation): unfold `Scheme.Opens.toScheme` so typeclass search finds the canonical Noetherian open-restriction instance.
attribute [local reducible] AlgebraicGeometry.Scheme.Opens.toScheme

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/- Lemma 52.12.1 (1): for a short exact sequence of coherent modules on
`Spec(A) ∖ V(setup.a)`, bijectivity of the canonical neighborhood-to-completion comparisons
for the left and right terms implies bijectivity for the middle term. -/

/- Lemma 52.12.1 (2): the source wording appears self-referential; the proof-intended
noncircular reading uses bijectivity of the middle and right comparisons to imply bijectivity
of the left comparison. -/

