/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Pairing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CoherentBounded

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded Scheme.Hom
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn DerivedExt
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section

universe u

/- Remark 48.27.2
The identity of the proper dualizing complex induces a trace pairing
`Extⁱ(K, ω) → Dual(H⁻ⁱ(K))` after an identification of the affine-derived field object
with `k`. -/

