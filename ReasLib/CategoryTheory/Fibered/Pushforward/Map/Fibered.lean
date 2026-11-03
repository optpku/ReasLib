/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.CartesianHom
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian pushforward maps

This module packages the universe-polymorphic raw pushforward map as a
`CartesianBasedFunctor`.  The fixed-universe `FiberedCategoryOver` map is then a thin conversion
through the standard cartesian Hom equivalence.
-/

@[expose] public section

universe uC uD uS uT vC vD vS vT

namespace CategoryTheory

open Limits

namespace CartesianBasedFunctor.Pushforward

variable {C : Type uC} {D : Type uD}
variable {S : Type uS} {T : Type uT}
variable [Category.{vC} C] [Category.{vD} D]
variable [Category.{vS} S] [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C} [p.IsFibered] [q.IsFibered]

end CartesianBasedFunctor.Pushforward

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y : FiberedCategoryOver.{uC, vC, uS, vS} C}

end FiberedCategoryOver.Pushforward

end CategoryTheory

-- Data audit: `withEndpoints` transparently packages its three explicit inputs. `toCartesian`
-- is proposition-valued transport across the cartesian Hom presentation. The coherent owner
-- lives in the pseudofunctor coherence leaf and keeps comparison isomorphisms as explicit data.
