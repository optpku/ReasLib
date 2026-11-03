/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.MorphismProperty

/- Lemma 35.26.4 (1): a morphism property that ascends under flat precomposition,
is Zariski-local on the source and target, and descends under surjective flat
precomposition between affine schemes is local on the source for the fpqc precoverage. -/

/- Lemma 35.26.4 (2): a morphism property that ascends under flat, locally finitely
presented precomposition, is Zariski-local on the source and target, and descends under
surjective such precomposition between affine schemes is local on the source for fppf. -/

/- Lemma 35.26.4 (3): a morphism property that ascends under étale precomposition,
is Zariski-local on the source and target, and descends under surjective étale
precomposition between affine schemes is local on the source for the étale precoverage. -/

/- Lemma 35.26.4 (4): a morphism property that ascends under smooth precomposition,
is Zariski-local on the source and target, and descends under surjective smooth
precomposition between affine schemes is local on the source for the smooth precoverage. -/

/- Lemma 35.26.4 (5): a morphism property that ascends under syntomic precomposition,
is Zariski-local on the source and target, and descends under surjective syntomic
precomposition between affine schemes is local on the source for the syntomic precoverage. -/

end AlgebraicGeometry.Scheme.MorphismProperty
