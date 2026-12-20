/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Center.Linear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base-ring linearity for module sheaves

If `O` is a sheaf of commutative `R`-algebras, its module sheaves are canonically
`R`-linear.  The action is built through the categorical center, so it is compatible
with restriction maps and does not install a competing global scalar instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe r u v w z

namespace SheafOfModules.CommAlg

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Sheaves of modules over the underlying ring sheaf of a sheaf of commutative `R`-algebras. -/
@[stacks 0CS6 "module sheaves over a commutative algebra sheaf"]
abbrev Modules (O : Sheaf J (CommAlgCat.{w} R)) :=
  SheafOfModules.{z} (CategoryTheory.Sheaf.CommAlg.ring O)

/-- The module-sheaf carrier has a direct zero-object owner.  Keeping this bridge next to
`Modules` avoids selecting an Abelian transfer instance at a different universe level in
homotopy and derived constructions. -/
@[stacks 0CS6 "zero object of module sheaves over a commutative algebra sheaf"]
noncomputable instance modulesHasZeroObject (O : Sheaf J (CommAlgCat.{w} R)) :
    HasZeroObject (Modules O) :=
  SheafOfModules.instHasZeroObject

variable (O : Sheaf J (CommAlgCat.{w} R))

/-- The base-ring map into the underlying local ring at an object of the site. -/
@[stacks 0CS6 "base ring map at a site object"]
def baseRingHom (U : Cᵒᵖ) :
    R →+* (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U :=
  algebraMap R (O.obj.obj U)

section Integral

variable {C₀ : Type u} [Category.{v} C₀]
variable {J₀ : GrothendieckTopology C₀}
variable [J₀.HasSheafCompose (forget₂ (CommAlgCat.{w} ℤ) CommRingCat.{w})]
variable [J₀.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O₀ : Sheaf J₀ (CommAlgCat.{w} ℤ))

end Integral

open scoped SheafOfModules.CommAlg

end SheafOfModules.CommAlg
