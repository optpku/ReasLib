/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Topos.InternalModule

/-!
# Solutions of the first-order deformation equation on ringed topoi

Given a first-order thickening `t` of ringed topoi, after identifying underlying topoi of the
target, a morphism `f` of ringed topoi, an `O`-module `G`, and a map `c : f⁻¹J ⟶ G` of
`f⁻¹O_B`-modules, a solution is a first-order thickening of `(Sh(C), O)` together with a
structure map `f⁻¹O_{B'} ⟶ O'` inducing `c`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open Sheaf.InternalModule

noncomputable section

universe u v

namespace RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [JC.HasSheafCompose (forget RingCat.{max u v})]
variable [JD.HasSheafCompose (forget RingCat.{max u v})]

variable [JD.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify JD CommRingCat.{max u v}]
variable [JD.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify JD AddCommGrpCat.{max u v}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable [JC.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]

variable {O : Sheaf JC CommRingCat.{max u v}}
variable {OB OB' : Sheaf JD CommRingCat.{max u v}}
variable (t : OB' ⟶ OB) [IsFirstOrderThickening t]

variable (G : SheafOfModules.{max u v} (ringSheaf JC O))

namespace Solution

variable {t f G c}

end Solution

end RingedSite.FirstOrderThickening
