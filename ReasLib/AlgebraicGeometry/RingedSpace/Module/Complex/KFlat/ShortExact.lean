/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.ShortExact
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-flat complexes on a ringed space

This leaf specializes the short-exact K-flatness owner to complexes of `𝒪_X`-modules.  The
termwise-flat API is canonical; the stalkwise-flat API is a source-facing bridge supplied by
`CochainComplex.isTermwiseFlat_iff`.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex.IsKFlat

variable {X : RingedSpace.{u}}
variable {S : ShortComplex (CochainComplex (Modules X) ℤ)}

end AlgebraicGeometry.RingedSpace.CochainComplex.IsKFlat

end
