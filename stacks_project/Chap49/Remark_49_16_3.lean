/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Different
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.FiniteFlatTrace
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.GenericEtale
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

/- Remark 49.16.3 (1): for a quasi-finite Gorenstein morphism `f : Y ⟶ X` of
compactifyable Cohen–Macaulay schemes over a Noetherian scheme with dualizing complex,
generically étale on `Y`, one has
`ωY ≅ f⁺*ωX ⊗ O_Y(W.different τ)`. -/

/- Remark 49.16.3 (2): for finite `f`, the trace section defining the different
corresponds under duality to the finite-flat trace map. -/

