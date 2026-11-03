/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.Algebraic.ResidueField
public import ReasLib.Algebra.WLocalIndEtale.Cover

/-!
# Relative w-local ind-étale lifts

The lift of `Cover A` along an algebra `A → B` inducing algebraic residue-field
extensions, obtained by specializing `B ⊗[A] Cover A` along the image of the
closed-points ideal of `Cover A`.
-/

@[expose] public section

universe u v

open Algebra.WLocalHull Algebra.IndEtaleEnvelope

namespace Algebra.WLocalIndEtale

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

end Algebra.WLocalIndEtale
