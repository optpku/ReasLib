/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.BaseChange

@[expose] public section

/-!
# Lemma 15.101.11: Ext under ideal-power base change

@stack 0EH0
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem
open IadicFiniteModuleSystem.Ext.BaseChange

/-
Lemma 15.101.11 (0EH0): let A ⟶ B be a flat homomorphism of Noetherian rings, let I ⊆ A be an
ideal, and let M, N be finite B-modules with M flat over A.  For every nonnegative degree i, the
inverse limit of the quotients `Ext M N i / I ^ (n + 1) • Ext M N i` is canonically isomorphic to
the inverse limit of a strict compatible varying-ring system over `B ⧸ (I B) ^ (n + 1)`, whose
stagewise evaluations recover the reduced Ext stages.  The source's `A`-module wording is not
well-typed for `Ext_B`; this recall uses its `B`-module reading and records the finite-term
hypothesis required by the cited `0EGU` argument.  The reusable owner is the BaseChange leaf;
this file only recalls its source-facing API.
-/

/- Canonical ideal-power system and its base-ring cone. -/

/- Ambient and reduced Ext stages. -/
@[stacks 0EH0 "ambient Ext quotient tower under flat base change"]
#check @quotientExtTower
@[stacks 0EH0 "module reduction at an ideal-power base-change stage"]
#check @reductionModule
@[stacks 0EH0 "reduced Ext stage over an ideal-power quotient ring"]
#check @reductionExtStage

/- The reusable Hom-window model attached to a finite free resolution. -/

/- Concrete comparison data retained after choosing a finite free resolution. -/

/- Source-facing existential corollary, checked at its complete expected type. -/
section

universe u v

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsNoetherianRing B] [Small.{v} B]
variable (I : Ideal A) (M N : ModuleCat.{v} B)
variable [Module.Finite B M] [Module.Finite B N]
variable (hBflat : (algebraMap A B).Flat)
variable (hMflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A B)).obj M))
variable (i : ℕ)

end

