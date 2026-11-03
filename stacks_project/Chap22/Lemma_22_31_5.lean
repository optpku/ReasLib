/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Localization
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.31.5 (0BYW): a K-projective source computes derived internal Hom by ordinary
fixed-source internal Hom, functorially in the target. -/

/- Property P is the source-facing sufficient condition for K-projectivity. -/

/- The reusable localization layer separates denominator inversion from the chosen derived
model. -/

