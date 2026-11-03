/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.FieldTheory.Galois.IntegralClosure.ProfiniteTame

@[expose] public section

open scoped Pointwise
open Ideal IsLocalRing Ideal.ResidueField.Invariant

universe u v w

namespace integralClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [IsGalois K L]

/- Lemma 58.13.5 -/

#check (integralClosure.tameRootIndex K :
  ∀ (m : Ideal (integralClosure A L)) (_ : m.IsMaximal), Set ℕ)

section ResidueAction

variable (m : Ideal (integralClosure A L)) [m.IsMaximal]

end ResidueAction

end integralClosure
