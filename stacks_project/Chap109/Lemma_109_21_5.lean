/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Semistable.Smooth
import StacksCheckRecall

/-!
# Smoothness of the moduli stacks of semistable curves

The structure morphisms `𝒞urves^{semistable} ⟶ Spec(Z)` and
`𝒞urves^{semistable}_g ⟶ Spec(Z)` are smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/- Lemma 109.21.5 (1): the structure morphism `𝒞urves^{semistable} ⟶ Spec(Z)`
is smooth. -/

/- Lemma 109.21.5 (2): the structure morphism
`𝒞urves^{semistable}_g ⟶ Spec(Z)` is smooth. -/

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
