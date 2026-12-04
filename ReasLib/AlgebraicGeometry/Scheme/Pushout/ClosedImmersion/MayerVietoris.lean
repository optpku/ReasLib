/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

/-!
# Mayer–Vietoris tools for closed-immersion pushouts

This module re-exports the closed-immersion pushout imports together with
pullback of free sheaves of modules, short exact complexes, and finite locally
free scheme morphisms. These are the geometric and sheaf-theoretic tools for
studying exact sequences on a scheme glued along a common closed subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

noncomputable section

variable {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
  [IsClosedImmersion i] [IsClosedImmersion j]

end

end AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
