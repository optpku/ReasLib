/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Quotient
public import ReasLib.RingTheory.RingHom.SquareZero.Module

/-!
# Dividing graded derivations over principal square-zero extensions

If the values of a homogeneous derivation are multiples of a chosen generator of a square-zero
kernel, division by that generator takes values in the quotient by its annihilator.  Under the
explicit descent and Leibniz conditions, these component maps assemble to a derivation on the
degreewise quotient graded algebra.
-/

@[expose] public section

noncomputable section

universe u v w

open RingHom.SquareZeroExtension

namespace ChainGradedAlgebra

namespace Derivation

variable {R' : Type u} {R : Type v} [CommRing R'] [CommRing R]
variable {f : R' →+* R} [f.IsSquareZeroExtension]
variable {A : ChainGradedAlgebra.{u, w} R'} {k : ℤ}

namespace IsDivisibleBy

variable  {g : Generator f}

end IsDivisibleBy

end Derivation

end ChainGradedAlgebra
