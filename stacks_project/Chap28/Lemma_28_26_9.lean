/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionRingProj
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 28.26.9: an invertible module whose positive homogeneous nonvanishing opens cover a
scheme determines a canonical morphism to the projective spectrum of its section ring,
with the basic-open, multiplicative comparison, section-identity, and local-isomorphism
properties. -/

