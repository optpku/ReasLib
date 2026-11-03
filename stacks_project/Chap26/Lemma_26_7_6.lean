/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

variable {R : CommRingCat.{u}}

/- Lemma 26.7.6: for an affine scheme `Spec R`, kernels and cokernels of quasi-coherent modules
are quasi-coherent.  The reusable owner is intentionally generic in `Scheme.Modules`; these
checks pin the chapter entry to the affine situation of the source. -/

/- Generic companion API for later non-affine reuse. -/

