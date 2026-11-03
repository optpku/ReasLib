/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Truncation
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
import StacksCheckRecall

/-!
@stack 018B

# Lemma 14.19.10 compatibility facade

ReasLib owns the coskeleton adjunctions and comparison isomorphisms. Mathlib owns coskeletality
and its unit-isomorphism criterion; ReasLib adds isomorphism invariance and monotonicity in the
truncation level.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SimplicialObject

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

section AmbientCoskeleton

variable (n : ℕ)

/- Lemma 14.19.10 (1): truncation at `n` has the canonical `n`-coskeleton as right adjoint. -/

/- The counit is invertible because right Kan extension along the fully faithful truncated-simplex
inclusion is reflective. -/

end AmbientCoskeleton

section FurtherTruncation

variable {n m : ℕ} (h : n ≤ m)

/- Lemma 14.19.10 (2): further truncation from level `m` to level `n` has right adjoint obtained by
taking the ambient `n`-coskeleton and truncating it back to level `m`. -/

variable (U : SimplicialObject.Truncated C n)

/- Lemma 14.19.10 (3): the `m`-coskeleton of the `m`-truncation of an `n`-coskeleton is
canonically isomorphic to that `n`-coskeleton. -/

/- The reusable objectwise owner needs only the two chosen coskeletons in this comparison. -/

/- The functorial comparison exposes its objectwise component without unfolding `NatIso`. -/

end FurtherTruncation

section Monotonicity

variable {n m : ℕ} (h : n ≤ m) (X : SimplicialObject C)

/- Lemma 14.19.10 (4): invertibility of the coskeleton unit is monotone in the truncation level. -/

/- The canonical owner-level formulation is monotonicity of `SimplicialObject.IsCoskeletal`. -/

end Monotonicity

end CategoryTheory
