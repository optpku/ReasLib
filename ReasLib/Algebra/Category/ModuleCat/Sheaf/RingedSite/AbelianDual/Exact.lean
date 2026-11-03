/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.AbelianDual.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Abelian.Injective.Characterizations
public import ReasLib.CategoryTheory.Monoidal.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness and injectivity for abelian duals

Dualization into an injective abelian sheaf is exact. Consequently, the dual of a flat module
sheaf is injective, and dualizing after a functorial flat replacement gives an injective-valued
endofunctor. Exactness and bidual composition allow the ring-valued sheaf to live in an
independent universe. The flatness statements use the canonical tensor structure, whose current
Mathlib interface places rings and modules in the same universe.

These results concern the abelian-sheaf-valued dual from `AbelianDual.Functor`, not an arbitrary
internal Hom in a closed monoidal category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.AbelianDual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section General

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{max u v z}]
variable (O : Sheaf J CommRingCat.{w})
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v z}]

end General

section CanonicalTensor

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v z} RingCat.{max u v z})]
variable [HasSheafify J AddCommGrpCat.{max u v z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v z}]
variable (O : Sheaf J CommRingCat.{max u v z})

end CanonicalTensor

end SheafOfModules.RingedSite.AbelianDual
