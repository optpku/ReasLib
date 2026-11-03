/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Big

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

/- Compatibility checks for the promoted big h-site API. -/
#check AlgebraicGeometry.Scheme.H.Big.site
#check (AlgebraicGeometry.Scheme.H.Big.map :
  ∀ {S T : Scheme.{u}}, (T ⟶ S) → Over T ⥤ Over S)
#check (AlgebraicGeometry.Scheme.H.Big.pullback :
  ∀ {S T : Scheme.{u}}, (T ⟶ S) → Over S ⥤ Over T)

end

end
