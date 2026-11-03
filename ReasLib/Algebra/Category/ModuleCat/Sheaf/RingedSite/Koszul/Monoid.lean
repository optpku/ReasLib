/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes as commutative monoid objects

The exterior unit and wedge product assemble into chain maps for the Koszul differential.  The
resulting object is the canonical commutative monoid in nonnegative chain complexes, where
commutativity uses the Koszul braiding.  This is the structural owner of the Koszul algebra; the
underlying chain complex and the componentwise exterior algebra remain available through
projection lemmas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.MonObj

noncomputable section

-- Universe-bounded tensor-colimit preservation makes the induced structures larger.
set_option synthInstance.maxSize 1024

universe u v

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.Koszul
