/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.OpenFlat

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.87.4 -/

#check (AlgebraicGeometry.Scheme.Etale.HasFiniteOpenDecomposition : Scheme.{u} → Prop)

#check (AlgebraicGeometry.Scheme.Hom.HasConnectedFiberOpens :
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop)

end AlgebraicGeometry.Scheme
