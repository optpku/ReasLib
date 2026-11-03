/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.Trivialized
import StacksCheckRecall

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TrivSqZeroExt

universe u v

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O O' O₁ O₂ : Sheaf J CommRingCat.{max u v}}

/- Remark 91.10.5 (1): after identifying underlying topoi, a first-order thickening is
trivial when its ring-sheaf projection admits a section. -/
@[stacks 08MG] #check (CategoryTheory.IsSplitEpi : (O' ⟶ O) → Prop)

/- Remark 91.10.5 (2): a chosen trivialization is a section of the projection. -/
@[stacks 08MG] #check (SheafOfModules.RingedSite.FirstOrderThickening.IsTrivialization :
  (O ⟶ O') → (O' ⟶ O) → Prop)

/- Remark 91.10.5 (3): the chosen section gives a splitting as sheaves of algebras. -/

/- Remark 91.10.5 (4): an algebra splitting respecting the original projection supplies
its chosen section. -/

/- Remark 91.10.5 (5): section-preserving algebra maps correspond to kernel-module maps.
The ring-sheaf convention is covariant; geometric morphisms reverse the ring-sheaf arrows. -/

end

/- Remark 91.10.5: in the fixed-topos algebra-sheaf presentation, the category of trivialized
first-order thickenings is equivalent to the category of modules over the base ring sheaf. -/

