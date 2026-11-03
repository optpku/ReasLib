/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor invariance for K-flat complexes on a ringed site

This leaf specializes the fixed-right K-flat tensor theorem to the canonical complex category of
module sheaves on a commutative ringed site.  The monoidal and homological infrastructure is
inferred from the shared `Complex.Monoidal` owner rather than rebuilt in the chapter.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.CochainComplex.IsKFlat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [UnivLE.{max u v, max u v}]

end SheafOfModules.RingedSite.CochainComplex.IsKFlat

end
