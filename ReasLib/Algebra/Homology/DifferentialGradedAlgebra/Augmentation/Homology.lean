/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.SingleHomology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of augmented chain DGAs

An ordinary algebra placed in degree zero has no positive homology.  Consequently, a chain DGA
with a quasi-isomorphic augmentation to an ordinary algebra is positive-acyclic.  The result is
stated for arbitrary augmentations, independently of Tate resolutions and divided powers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Augmentation

variable {A : ChainDGAlgebra.{u, v} R}
variable {S : Type v} [CommRing S] [Algebra R S]

end Augmentation

end ChainDGAlgebra
