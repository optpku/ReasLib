/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sets.Compacts
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteKernel
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open

/-!
# Neighborhood completion

This file constructs the comparison from sections on open neighborhoods of a closed
subscheme to sections on its infinitesimal neighborhoods.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

set_option allowUnsafeReducibility true in
-- Local declaration justification (localized automation): unfold `Scheme.Opens.toScheme` so typeclass search finds the canonical Noetherian open-restriction instance.
attribute [local reducible] AlgebraicGeometry.Scheme.Opens.toScheme

namespace AlgebraicGeometry.Scheme.CoherentCompletion

variable {X : Scheme.{u}} [IsNoetherian X]

/-- The support of ideal-sheaf data, regarded as a compact subset of a Noetherian scheme. -/
def compactSupport (I : X.IdealSheafData) : Compacts X :=
  ⟨(I.support : Set X), NoetherianSpace.isCompact _⟩

/-- The diagram of sections of `M` over the open neighborhoods of the closed support of `I`,
ordered by reverse inclusion. -/
abbrev neighborhoodSectionsDiagram (I : X.IdealSheafData) (M : X.Modules) :
    (compactSupport I).openNhdsᵒᵖ ⥤ Type u :=
  let inclusion : (compactSupport I).openNhds →o Opens X :=
    ⟨Subtype.val, fun _ _ h ↦ h⟩
  inclusion.toFunctor.op ⋙ M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat

end AlgebraicGeometry.Scheme.CoherentCompletion
