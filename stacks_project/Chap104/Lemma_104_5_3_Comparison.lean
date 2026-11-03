/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SmallSites
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SiteComparison
import StacksCheckRecall

/-!
# Derived quasi-coherent site comparisons

The comparison results are provided by the mathematical owners imported above.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 104.5.3: inverse image and lower shriek compare the large-site
parasitic derived quotients with the small-site quasi-coherent categories. -/

variable {S : Scheme.{u}} (X : GroupoidsOver S) 

end AlgebraicGeometry.AlgebraicStack
