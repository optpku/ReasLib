/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Basic.UnivLE
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite limits of flat left Kan extensions of type-valued presheaves

A representably flat functor makes the comma categories indexing its presheaf left Kan
extension filtered. When those categories have small object types, their colimits in `Type w`
commute with finite limits. The category object and morphism universes may vary independently.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w uC vC uD vD

namespace CategoryTheory.Functor

end CategoryTheory.Functor
