/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallRepresentative
public import StacksCheckRecall

@[expose] public section

open CategoryTheory

namespace CategoryTheory.PresheafOfModules.Cochain

/- Lemma 21.43.7 (0GYY): every representative contains a uniformly small subcomplex which is
still a representative of the same derived object. -/

#check @derivedObjectCardinal

#check @representationIsoOfSubcomplex

end CategoryTheory.PresheafOfModules.Cochain
