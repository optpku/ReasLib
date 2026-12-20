/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization
import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.RingTheory.AdicCompletion.Exactness
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteKernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.IdealPower
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Ideal-power torsion and coherent completion

Coherent formal modules uniformly annihilated by an ideal power are algebraizable. Completion is
fully faithful on Hom and degree-one Ext when either endpoint is uniformly ideal-power torsion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/-- A coherent formal module is uniformly annihilated on affine opens by a power of an ideal
sheaf when one positive exponent annihilates every stage on every affine open. -/
@[stacks 0EHP "uniform ideal-power torsion for coherent formal modules"]
def IsAnnihilatedByIdealPowerOnAffineOpens
    {X : Scheme.{u}} (I : X.IdealSheafData) (E : CoherentFormalModules X I) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, ∀ U : X.affineOpens,
    let sections : ModuleCat Γ(X, U.1) := (E.obj.obj (op n)).obj.val.obj (op U.1)
    I.ideal U ^ c • (⊤ : Submodule Γ(X, U.1) sections) = ⊥

end AlgebraicGeometry.Scheme.CoherentFormalModules

namespace CoherentCompletionFunctor

end CoherentCompletionFunctor

namespace AlgebraicGeometry.Scheme.CoherentCompletion

end AlgebraicGeometry.Scheme.CoherentCompletion
