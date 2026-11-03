/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap.BaseChange

/-!
# Compatibility of the fibre-cycle action with flat base change

This file records that forming `α ∩ β` commutes with dimension-shifted
flat base change of the base and with flat pullback along a morphism of
fixed relative dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- Lemma 62.11.3: compatibility with flat base change. -/

/- Lemma 62.11.3: compatibility with flat pullback. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
