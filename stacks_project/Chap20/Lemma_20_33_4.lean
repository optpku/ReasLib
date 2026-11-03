/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.MayerVietoris
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-
Lemma 20.33.4: if `U ⊔ V = ⊤`, the restriction and overlap-difference maps on open
hypercohomology fit into the five-term Mayer--Vietoris exact segment.  The reusable owner first
constructs restriction along an arbitrary inclusion `W ≤ U`, including the exact scalar-change
functor and its derived natural transformation, and then forms the two biproduct maps.  Thus the
chapter statement has no local derived-category instances or locally rebuilt restriction API.
-/

namespace AlgebraicGeometry.RingedSpace

/- The fine-grained restriction and displayed Mayer--Vietoris maps used by the main statement. -/
@[stacks 08BX "open-section restriction functor"]
#check @ModuleDerived.Sections.restrictionFunctor

/- Companion form: derived sections over global scalars themselves form a distinguished
Mayer--Vietoris triangle. -/

end AlgebraicGeometry.RingedSpace

end
