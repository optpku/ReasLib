/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ModuleProRealization
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Depth
public import ReasLib.AlgebraicGeometry.Scheme.InfinitesimalFiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Restriction to open infinitesimal fibres

Let `X` be a scheme over a local ring and let `Z` be a closed subset of `X`.
A coherent formal module on the complement of `Z` is taken along the pullback of
the maximal ideal. For each positive stage, `onInfinitesimalFiber` pulls the
stage module back to the open part of the corresponding infinitesimal fibre
lying over that complement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/-- The stage of a coherent formal module pulled back to the open infinitesimal fibre. -/
noncomputable def onInfinitesimalFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (Z : Closeds X)
    (F : CoherentFormalModules (Scheme.Opens.toScheme Z.compl)
      (((Scheme.idealSheafDataOfIdealOnSpec (IsLocalRing.maximalIdeal R)).comap f).comap
        (Scheme.Opens.ι Z.compl))) (n : ℕ+) :
    (Scheme.Opens.toScheme (InfinitesimalFiber.openComplement f Z n)).Modules :=
  (Scheme.Modules.pullback
    (AlgebraicGeometry.morphismRestrict (InfinitesimalFiber.inclusion f n) Z.compl)).obj
      (((F.obj).obj (op (n : ℕ))).obj)

end AlgebraicGeometry.Scheme.CoherentFormalModules
