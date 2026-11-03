/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Remark 48.12.5: for a proper flat finitely presented morphism to a quasi-compact
quasi-separated scheme, the relative dualizing complex is the right adjoint applied to
the structure sheaf, it induces every counit through the projection formula, and its
complex and trace commute with arbitrary quasi-compact quasi-separated base change. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
