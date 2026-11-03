/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect

@[expose] public section

/-!
# Locally strictly perfect complexes on ringed sites

This leaf owns local strict perfectness for complexes of module sheaves on a bundled ringed
site.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

section

variable [UnivLE.{max u v, w}]



namespace LocallyStrictlyPerfect

end LocallyStrictlyPerfect

end

end RingedSite.CochainComplex
