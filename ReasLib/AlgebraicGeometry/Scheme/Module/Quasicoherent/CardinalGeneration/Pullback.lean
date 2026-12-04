/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration

/-!
# Pullback and cardinal-bounded generation of quasi-coherent modules

This module re-exports quasi-coherence as an object property on the fibers of
the module-sheaf descent pseudofunctor. It also exports the condition that a
module sheaf admit local generating families of cardinality at most a given
cardinal on each chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
