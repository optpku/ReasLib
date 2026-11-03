/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes and dualizability on commutative ringed sites

For the canonical K-flat tensor product on the derived category of modules over a commutative
ring sheaf, a perfect object is right-dualizable.  Perfectness remains an object property; it is
not installed as a typeclass merely to synthesize duality data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

set_option checkBinderAnnotations false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

end RingedSite.Hom.ModuleDerived
