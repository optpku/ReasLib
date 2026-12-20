/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally finite products of commutative-ring sheaves

This file packages the site-theoretic infrastructure behind decompositions of a commutative-ring
sheaf as a locally finite product.  Triviality is expressed categorically by terminality: the
category of commutative rings has a terminal trivial ring but no zero object.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v w uι uκ

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A commutative-ring-valued sheaf is trivial when it is terminal in the sheaf category. -/
@[stacks 0FPG "trivial factor sheaf", stacks 0FPY "trivial factor sheaf"]
def IsTrivialRing (F : Sheaf J CommRingCat.{w}) : Prop :=
  Nonempty (IsTerminal F)

namespace RingFamily

variable {ι : Type uι}

/-- The support of a family of commutative-ring-valued sheaves after restriction to the slice
site over `U`. -/
def supportOver (F : ι → Sheaf J CommRingCat.{w}) (U : C) : Set ι :=
  {i | ¬ IsTrivialRing ((F i).over U)}

/-- A family of commutative-ring-valued sheaves is locally finite when every object of the site
has a covering on whose members only finitely many restricted factors are nontrivial. -/
@[stacks 0FPG "locally finite family of factor sheaves",
  stacks 0FPY "locally finite family of factor sheaves"]
def IsLocallyFinite (F : ι → Sheaf J CommRingCat.{w}) : Prop :=
  ∀ U : C, ∃ T : J.Cover U, ∀ a : T.Arrow, (supportOver F a.Y).Finite

end RingFamily

/-- A specified product decomposition of a commutative-ring-valued sheaf whose family of
factors is locally finite on the site. -/
@[stacks 0FPG "locally finite product decomposition of a ring sheaf",
  stacks 0FPY "locally finite product decomposition of a ring sheaf"]
structure LocallyFiniteProduct
    (O : Sheaf J CommRingCat.{w}) (ι : Type uι) [Small.{w} ι] where
  /-- The indexed family of factor sheaves. -/
  factor : ι → Sheaf J CommRingCat.{w}
  /-- The specified identification of the original sheaf with the categorical product of the
  factor sheaves. -/
  productIso : O ≅ ∏ᶜ factor
  /-- The factor family is locally finite. -/
  localFinite : RingFamily.IsLocallyFinite factor

namespace LocallyFiniteProduct

variable {ι : Type uι} [Small.{w} ι]
variable {O : Sheaf J CommRingCat.{w}}

/-- The projection from a locally finite product decomposition to one of its factor sheaves. -/
def π (D : LocallyFiniteProduct O ι) (i : ι) : O ⟶ D.factor i :=
  D.productIso.hom ≫ Limits.Pi.π D.factor i

end LocallyFiniteProduct

end CategoryTheory.Sheaf
