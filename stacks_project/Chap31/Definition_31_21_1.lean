/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

open CategoryTheory

universe u

/- Definition 31.21.1 (1): an immersion is regular when it factors through an open subscheme
as a regular closed immersion. -/
@[stacks 063J] #check (@AlgebraicGeometry.IsRegularImmersion :
  ∀ {X Z : AlgebraicGeometry.Scheme.{u}}, (Z ⟶ X) → Prop)

#check (@AlgebraicGeometry.isRegularImmersion_iff :
  ∀ {X Z : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ X),
    AlgebraicGeometry.IsRegularImmersion i ↔
      AlgebraicGeometry.IsImmersion i ∧
        ∃ U : X.Opens, ∃ j : Z ⟶ U.toScheme,
          AlgebraicGeometry.IsRegularClosedImmersion j ∧ j ≫ U.ι = i)

/- Definition 31.21.1 (2): an immersion is Koszul-regular when it factors through an open
subscheme as a Koszul-regular closed immersion. -/

/- Definition 31.21.1 (3): an immersion is `H_1`-regular when it factors through an open
subscheme as an `H_1`-regular closed immersion. -/

/- Definition 31.21.1 (4): an immersion is quasi-regular when it factors through an open
subscheme as a quasi-regular closed immersion. -/

