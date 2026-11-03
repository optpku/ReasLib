/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariskiLocalization.Existence
import StacksCheckRecall

@[expose] public section

/-!
# Remark 61.6.9

Lemmas 61.6.1, 61.6.2, Proposition 61.6.6, and Lemma 61.6.8 remain true after
replacing ind-Zariski by the stronger Bhatt–Scholze stage
`RingHom.IndZariskiLocalization`. Stacks retains `RingHom.IndZariski` as the
working owner, as the analogue of `RingHom.IndEtale`.
-/

universe u v

open Algebra PrimeSpectrum

/- Remark 61.6.9 (1): Lemma 61.6.1 remains valid with ind-Zariski replaced by
ind-(Zariski localization). For a ring `A` and a closed subset `T` of
`ConnectedComponents (PrimeSpectrum A)`, there exists a surjective
ind-(Zariski localization) ring map `f : A →+* B` such that
`PrimeSpectrum.comap f` has range `ConnectedComponents.mk ⁻¹' T`. -/

/- Remark 61.6.9 (2): Lemma 61.6.2 remains valid with ind-Zariski replaced by
ind-(Zariski localization). For a ring `A`, a profinite space `T`, and a
continuous map `φ : C(T, ConnectedComponents (PrimeSpectrum A))`, there exists
an ind-(Zariski localization) ring map `f : A →+* B` realizing `φ` by a
cartesian square and a homeomorphism of connected-components spaces. -/

/- Remark 61.6.9 (3): Proposition 61.6.6 remains valid with ind-Zariski
replaced by ind-(Zariski localization). If `f : A →+* B` identifies local
rings, then there exists a faithfully flat ind-(Zariski localization)
`g : B →+* B'` such that `g.comp f` is an ind-(Zariski localization). -/

/- Remark 61.6.9 (4): Lemma 61.6.8 remains valid with ind-Zariski replaced by
ind-(Zariski localization). For a commutative ring `A`, there exists a
faithfully flat ind-(Zariski localization) `f : A →+* B` such that `B`
satisfies the equivalent conditions of Lemma 61.6.7. -/

