/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily.Uniqueness

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

/-
Lemma 20.45.4: under the covering, overlap-generation, and local negative self-Ext hypotheses,
two bundled realizations are uniquely compatibly isomorphic, and every realized ambient object
has vanishing negative self-Ext.  Bundling each realization removes four parallel public inputs.
-/

@[stacks 0D68 "open-family overlap generation"]
#check @OpenFamily.GeneratesOverlaps

end
