/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PurelyInseparable.DeRhamMap
import StacksCheckRecall

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

universe u

namespace PurelyInseparableTrace.Higher

variable (p : ℕ) (hp : p.Prime)
variable (Λ R S : Type u) [CommRing Λ] [CommRing R] [CommRing S]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable [Algebra R S] [Algebra Λ S] [IsScalarTower Λ R S]
variable (a : R) (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a))

/- Remark 54.2.3 (1): degreewise, the higher trace agrees with the canonical relative de Rham
map. -/

/- Remark 54.2.3 (2): the degree-zero component of the canonical relative de Rham map is zero. -/

/- Remark 54.2.3 (3): the canonical relative de Rham map commutes with wedge multiplication by a
form from `R`. -/

end PurelyInseparableTrace.Higher
