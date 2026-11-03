/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalProperties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction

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
