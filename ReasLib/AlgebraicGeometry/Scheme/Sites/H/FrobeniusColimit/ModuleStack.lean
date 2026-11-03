/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.TwoGenerator.FrobeniusColimit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.FrobeniusColimit.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.GroupoidDescent
public import ReasLib.AlgebraicGeometry.Scheme.Spec.AlmostBlowup.FrobeniusColimit

/-!
# The stack of finite locally free Frobenius-colimit modules

Finite locally free modules over Frobenius-colimit structure sheaves form a stack in groupoids
for the h topology.  Over a quasi-compact and quasi-separated object, its fibre is equivalent
to the Frobenius colimit of vector bundles.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ChosenBigHSite.FrobeniusColimit

end AlgebraicGeometry.ChosenBigHSite.FrobeniusColimit
