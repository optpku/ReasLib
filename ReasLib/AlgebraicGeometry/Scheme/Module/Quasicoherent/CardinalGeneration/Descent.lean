/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration

/-!
# Cardinal-bounded local generation and fpqc descent

This module re-exports fpqc covering families and quasi-coherence as an object
property in the descent pseudofunctor for scheme modules. It also re-exports
`SheafOfModules.IsKappaGenerated`, which requires local generating families
whose cardinalities are bounded by a fixed cardinal on every chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
