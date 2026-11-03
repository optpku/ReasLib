/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Iso
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Cocontinuous.StructureIso
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.Complex
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian

/-!
# Cartesian objects of `D(O)` on a ringed total localization

An object of `D(O)` on `((C / K)_total, O)` is cartesian when every simplex-operator
comparison `L(f_φ)^* E_m ⟶ E_n` is an isomorphism. Stage restriction is the exact
derived functor of `g_n^*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Sheaf.InternalModule (underlyingApp)
open Functor Grothendieck
open RingedSite RingedSite.Hom
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite    
      overMap 
      )

variable [UnivLE.{max u v, w}] [UnivLE.{max ι u v, w}]

namespace ModuleDerived

end ModuleDerived

end RingedSite.Localization.AtSimplicialSR
