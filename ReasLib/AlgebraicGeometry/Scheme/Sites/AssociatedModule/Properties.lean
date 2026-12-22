/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback

/-!
# Properties of associated modules on standard sites

This module records the module properties preserved and reflected by the
associated-module equivalences on standard big and small scheme sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- The module properties preserved and reflected by associated modules on
standard sites without an additional Noetherian hypothesis. -/
structure Property where
  /-- The code of the selected property, with twelve unindexed choices and two
  indexed families. -/
  code : Fin 12 ⊕ (Bool × ℕ)

namespace Property

/-- Freeness. -/
def free : Property := ⟨.inl 0⟩

/-- Finite freeness. -/
def finiteFree : Property := ⟨.inl 1⟩

/-- Global generation. -/
def globallyGenerated : Property := ⟨.inl 2⟩

/-- Generation by a fixed finite number of global sections. -/
def generatedBy (r : ℕ) : Property := ⟨.inr (false, r)⟩

/-- Finite global generation. -/
def finiteGloballyGenerated : Property := ⟨.inl 3⟩

/-- Existence of a global presentation. -/
def globalPresentation : Property := ⟨.inl 4⟩

/-- Existence of a finite global presentation. -/
def finiteGlobalPresentation : Property := ⟨.inl 5⟩

/-- Finite local freeness. -/
def finiteLocallyFree : Property := ⟨.inl 6⟩

/-- Local generation by sections. -/
def locallyGenerated : Property := ⟨.inl 7⟩

/-- Local generation by a fixed finite number of sections. -/
def locallyGeneratedBy (r : ℕ) : Property := ⟨.inr (true, r)⟩

/-- Finite type. -/
def finiteType : Property := ⟨.inl 8⟩

/-- Quasi-coherence. -/
def quasicoherent : Property := ⟨.inl 9⟩

/-- Finite presentation. -/
def finitePresentation : Property := ⟨.inl 10⟩

/-- Flatness. -/
def flat : Property := ⟨.inl 11⟩

end Property

end AlgebraicGeometry.Scheme.AssociatedModule
