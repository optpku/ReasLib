/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PropertyC

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig

universe u

export AlgebraicGeometry.Scheme.Etale.SmallToBig
  (hasPropertyC  )

#check (AlgebraicGeometry.Scheme.Etale.SmallToBig.hasPropertyC :
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), Prop)

