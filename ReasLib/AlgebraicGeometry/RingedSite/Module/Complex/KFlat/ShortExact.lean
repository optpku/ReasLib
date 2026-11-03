/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes in short exact sequences on a ringed site

For a short exact sequence of cochain complexes, termwise flatness of the cokernel makes
K-flatness a two-out-of-three property.  The termwise-flat hypothesis uses the generic
`HomologicalComplex.IsTermwiseFlat` owner explicitly; it is not a typeclass.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.CochainComplex.IsKFlat

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

variable {S : ShortComplex (CochainComplex (ringedSiteModuleCategory J 𝒪) ℤ)}

end

end SheafOfModules.RingedSite.CochainComplex.IsKFlat
