/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.LocalCohomology
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Annihilator

/-!
# Local cohomology and depth in coherent completion

This module collects the local cohomology imports for studying depth under
completion and on the complement of the defining closed subset. It also re-exports
the relationship between support and annihilator ideals for modules.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace IdealComplement

open CoherentCompletion

end IdealComplement
end AlgebraicGeometry.Scheme.Modules
