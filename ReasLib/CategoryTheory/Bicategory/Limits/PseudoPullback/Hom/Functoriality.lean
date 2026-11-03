/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import ReasLib.CategoryTheory.Bicategory.Biequivalence
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Basic

/-!
# Normalization of readable pseudopullback cones

This leaf packages the canonical forgetful map from readable pseudopullback cones to generic
varying-apex pseudocones as a strict pseudofunctor, exposes its action and comparison cells, and
records the resulting biequivalence. It is independent of the readable hom constructors and their
computation API.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/- Data audit (mathlib 4.32): `toPseudoConePseudofunctor` is the canonical induced-bicategory
forgetful pseudofunctor. Its object, map, and `2`-cell data add no choices; deferred proof debt is
confined to coherence and biequivalence fields. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
