/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Flattening.InDimensions.Etale
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Flattening

/- Lemma 38.27.2 (1): the flat-in-dimensions subfunctor for a module is contained in
the corresponding subfunctor after pulling the module back along an étale morphism. -/

/- Lemma 38.27.2 (2): if the image of an étale morphism contains the relative assassin,
then pulling back the module along it does not change the flat-in-dimensions subfunctor. -/

end Scheme.Flattening
end AlgebraicGeometry
