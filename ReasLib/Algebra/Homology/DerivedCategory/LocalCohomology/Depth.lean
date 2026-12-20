/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Depth from local cohomology

Over a Noetherian ring, `Ideal.derivedDepth` measures the initial vanishing of local cohomology
with support in an ideal for a bounded-below complex with finitely presented cohomology.
It is the supremum in `WithTop ℤ` of the bounds below which all local cohomology groups vanish.
Over a local ring, `CategoryTheory.DerivedCategory.depth` uses the maximal ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace Ideal

/-- The depth of a bounded-below complex with coherent cohomology relative to `I` is the
largest extended integer below which its local cohomology supported at `I` vanishes. -/
noncomputable def derivedDepth
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (RΓ : DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory.IdealPowerTorsion I)
    (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion I ⊣ RΓ)
    (K : DerivedCategory.Plus.CohomologyIn
      (ModuleCat.isFinitePresentation A)) : WithTop ℤ :=
  sSup {m : WithTop ℤ | ∀ i : ℤ, (i : WithTop ℤ) < m →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
      (RΓ.obj ((DerivedCategory.Plus.CohomologyIn.ambient
        (ModuleCat.isFinitePresentation A)).obj K)).obj)}

end Ideal

namespace CategoryTheory.DerivedCategory

/-- Over a local Noetherian ring, the depth of a bounded-below coherent complex is its depth
relative to the maximal ideal. -/
noncomputable abbrev depth
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (RΓ : DerivedCategory (ModuleCat.{u} A) ⥤
      IdealPowerTorsion (IsLocalRing.maximalIdeal A))
    (hRΓ : IdealPowerTorsion.inclusion (IsLocalRing.maximalIdeal A) ⊣ RΓ)
    (K : Plus.CohomologyIn (ModuleCat.isFinitePresentation A)) : WithTop ℤ :=
  (IsLocalRing.maximalIdeal A).derivedDepth RΓ hRΓ K

end CategoryTheory.DerivedCategory
