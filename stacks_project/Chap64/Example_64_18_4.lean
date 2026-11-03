/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantMulByKernel
import StacksCheckRecall

/-!
# Multiplication by `ℓ` on the constant `ℤ_[ℓ]`-sheaf

The source-facing checks for Example 64.18.4 use the generalized construction in `ReasLib`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
variable [HasSheafify (Spec (CommRingCat.of ℂ)).smallEtaleTopology AddCommGrpCat.{0}]
variable [∀ (Y : Scheme.{0}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{0}]

/-! Example 64.18.4 -/

/- Example 64.18.4 (1): each stage map of multiplication by `ℓ` is `ℓ • 𝟙`. -/

/- Example 64.18.4 (2): each naive kernel stage is isomorphic to the constant `ZMod ℓ`-sheaf. -/

/- Example 64.18.4 (3): every successor of the naive kernel system is zero. -/

/- Example 64.18.4 (4): every stable-image stage is the zero sheaf. -/

/- Example 64.18.4 (5): the stable-image system is zero. -/

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
