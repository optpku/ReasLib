/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Module
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

universe u

/- Lemma 29.11.6: let `S` be a scheme and let `A` be a quasi-coherent
`𝒪_S`-algebra. Then an `A`-module is quasi-coherent as an `𝒪_S`-module if and only if it is
quasi-coherent as an `A`-module. -/

