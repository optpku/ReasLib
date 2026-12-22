/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatible direct systems of commutative algebras

This leaf supplies the small algebra-facing layer over mathlib's raw
`Ring.DirectLimit` construction.  In particular, a compatible family of ring
maps between two systems induces an explicit algebra structure on their direct
limits.  It deliberately does not register that structure as a global
instance: its coherence proof is genuine input data and cannot be recovered
from the two direct-limit rings alone.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

namespace Algebra

variable {I : Type u} [Preorder I]
variable {R : I → Type v} {S : I → Type w}
variable [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
variable {ρ : ∀ i j, i ≤ j → R i →+* R j}
variable {σ : ∀ i j, i ≤ j → S i →+* S j}

/-- The canonical map from a stage of a commutative-ring direct system to its
direct limit induces an algebra structure on the direct limit over that stage.
The stage is explicit because the target alone does not select one stage;
registering every such action globally would create competing algebra instances. -/
@[reducible, stacks 05LI "direct-limit stage algebra"]
noncomputable def stageAlgebra
    {A : I → Type v} [∀ i, CommRing (A i)]
    (f : ∀ i j, i ≤ j → A i →+* A j) (i : I) :
    Algebra (A i) (Ring.DirectLimit A (fun i j h ↦ f i j h)) :=
  (Ring.DirectLimit.of A (fun i j h ↦ f i j h) i).toAlgebra

/-- A compatible family of maps between commutative-ring systems equips the
target direct limit with an explicit algebra structure over the source direct
limit.  The coherence proof remains an explicit parameter, so this is a
constructor rather than a global instance. -/
@[stacks 07BQ "direct-limit algebra structure", reducible]
noncomputable def mapAlgebra
    (g : ∀ i, R i →+* S i)
    (hcomm : ∀ ⦃i j : I⦄ (h : i ≤ j), (g j).comp (ρ i j h) = (σ i j h).comp (g i)) :
    Algebra (Ring.DirectLimit R (fun i j h ↦ ρ i j h))
      (Ring.DirectLimit S (fun i j h ↦ σ i j h)) :=
  (Ring.DirectLimit.map g fun _ _ h ↦ hcomm h).toAlgebra

/-- A family of algebra maps compatible with both transition systems induces
a ring homomorphism between their direct limits. This map is common to
Kähler differentials and both constructions of the cotangent complex. -/
noncomputable abbrev mapOfAlgebras [∀ i, Algebra (R i) (S i)]
    (hcomm : ∀ ⦃i j : I⦄ (h : i ≤ j),
      (algebraMap (R j) (S j)).comp (ρ i j h) =
        (σ i j h).comp (algebraMap (R i) (S i))) :
    Ring.DirectLimit R (fun i j h ↦ ρ i j h) →+*
      Ring.DirectLimit S (fun i j h ↦ σ i j h) :=
  Ring.DirectLimit.map (fun i ↦ algebraMap (R i) (S i)) fun _ _ h ↦ hcomm h

end Algebra

end Ring.DirectLimit
