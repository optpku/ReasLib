/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Gorenstein

/-!
# Gorenstein curves

There is an open substack 𝒞urves^{Gorenstein} ⊂ 𝒞urves classifying Gorenstein
families of curves, equivalently proper Gorenstein schemes of dimension at most
one over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/- Lemma 109.12.1. Gorenstein families of curves form an open substack,
with membership characterized by the structure morphism and, over a field,
by Gorensteinness of the proper scheme of dimension at most one. -/

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
