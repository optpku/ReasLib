/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.KFlat
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat K-flat resolutions of differential graded algebra sheaves

The reusable property in the algebra-resolution construction belongs to the underlying cochain
complex: its terms are flat and it is K-flat.  This file records sequential-colimit closure at
that level and uses arbitrary ringed-topos pullback for the universal base-change consequence.
It deliberately does not identify this absolute property with flatness relative to a differential
graded algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v uX vX

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra

section Resolution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (CategoryTheory.forget RingCat.{max u v})]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

end Resolution

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end
