/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction.Regular
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalSectionMul.Unit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally principal regular ideal sheaves

A principal chart identifies the restriction of an ideal sheaf with the structure module so that
the ideal inclusion becomes multiplication by one local section.  The corresponding property is
equivalent to finite local freeness of rank one; tensor invertibility is then supplied by the
canonical rank-one instance.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped ModuleRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

namespace Chart

end Chart

namespace IsRegularPrincipal

end IsRegularPrincipal

end AlgebraicGeometry.RingedSpace.IdealSheaf
