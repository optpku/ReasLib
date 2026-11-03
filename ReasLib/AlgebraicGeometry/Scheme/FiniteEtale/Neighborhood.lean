/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.WithBot
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsNoetherian X]

/-- The open of `X` underlying an open neighborhood of the support of `I`. -/
abbrev openNhdsAsOpen (I : X.IdealSheafData)
    (V : (CoherentCompletion.compactSupport I).openNhds) : X.Opens :=
  V.val

/-- The open subscheme of an open neighborhood of the support of `I`. -/
abbrev openNhdsScheme (I : X.IdealSheafData)
    (V : (CoherentCompletion.compactSupport I).openNhds) : Scheme.{u} :=
  (openNhdsAsOpen I V).toScheme

/-- The open immersion of an open neighborhood of the support of `I`. -/
abbrev openNhdsι (I : X.IdealSheafData)
    (V : (CoherentCompletion.compactSupport I).openNhds) :
    openNhdsScheme I V ⟶ X :=
  (openNhdsAsOpen I V).ι

namespace FiniteEtaleNeighborhood

/-- Open neighborhoods of the support, ordered by inclusion, with the closed subscheme as
an additional bottom index. -/
abbrev Index (I : X.IdealSheafData) :=
  WithBot (CoherentCompletion.compactSupport I).openNhds

end FiniteEtaleNeighborhood

end AlgebraicGeometry.Scheme
