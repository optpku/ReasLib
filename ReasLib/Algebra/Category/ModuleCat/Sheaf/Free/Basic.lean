/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Free
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero

/-!
# Free Sheaves of Modules

Source-independent predicates for a sheaf of modules that is isomorphic to a free sheaf, or to
a free sheaf on a finite indexing type.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {𝒪 : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The standard free sheaf of `𝒪`-modules of rank `n`, with its basis lifted to the coefficient
universe. -/
noncomputable abbrev freeFin (n : ℕ) : SheafOfModules.{w} 𝒪 :=
  free (ULift.{w} (Fin n))

/-- A sheaf of `𝒪`-modules is free when it is isomorphic to
`SheafOfModules.free I` for some index type `I`. -/
@[stacks 03DE "(1)"]
class IsFree (F : SheafOfModules.{w} 𝒪) : Prop where
  exists_iso_free : ∃ I : Type w, Nonempty (F ≅ free I)

/-- A sheaf of `𝒪`-modules is finite free when it is isomorphic to
`SheafOfModules.free I` for a finite index type `I`. -/
@[stacks 03DE "(2)"]
class IsFiniteFree (F : SheafOfModules.{w} 𝒪) : Prop where
  exists_iso_free : ∃ I : Type w, Finite I ∧ Nonempty (F ≅ free I)

namespace IsFree

end IsFree

namespace IsFiniteFree

end IsFiniteFree

end SheafOfModules
