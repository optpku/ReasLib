/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
import StacksCheckRecall

/-! # Quasi-coherent modules on an algebraic space

@stack 03G9

The actual object property and its full subcategory are owned by the public library.
-/

@[expose] public section

universe u

/- Definition 66.29.1 (1): a quasi-coherent 𝒪_X-module on an algebraic space X over a scheme S
is a quasi-coherent module on the ringed site (X_étale, 𝒪_X) in the sense of
SheafOfModules.IsQuasicoherent. -/

/- Definition 66.29.1 (2): the category of quasi-coherent sheaves on X is denoted QCoh(𝒪_X). -/

