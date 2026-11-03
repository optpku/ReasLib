/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Compatibilities

/-!
# Compatibilities of operations on families of cycles on fibres

This file records the seven fibrewise compatibilities of base change,
restriction, flat pullback, and proper pushforward for families of cycles on
scheme-theoretic fibres.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace FiberCycleFamily

/- Lemma 62.5.1 (1): base change is functorial for pasted cartesian squares. -/

/- Lemma 62.5.1 (2): restriction combines base change and flat pullback. -/

/- Lemma 62.5.1 (3): flat pullback commutes with base change. -/

/- Lemma 62.5.1 (4): flat pullback is functorial with degree reindexing. -/

/- Lemma 62.5.1 (5): proper pushforward commutes with base change. -/

/- Lemma 62.5.1 (6): proper pushforward is functorial. -/

/- Lemma 62.5.1 (7): proper pushforward commutes with flat pullback. -/

end FiberCycleFamily
end AlgebraicGeometry.Scheme.Hom
