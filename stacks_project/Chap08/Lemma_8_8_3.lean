/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.PrecompLift
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Lift
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition.Stackification
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.8.3: precomposition by a stackification gives an equivalence of hom-categories into
every stack. -/

#check @Bicategory.precomp

/- Downstream constructions that must retain the selected inverse use the explicit
quasi-inverse lift API rather than choosing data from the proposition above. -/

/- The fixed-universe stack-Hom API specializes the same neutral construction. Its owner name
records that explicit quasi-inverse data, rather than a stackification proof, is the input. -/

end CategoryTheory
