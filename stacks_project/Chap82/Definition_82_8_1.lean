/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.IntegralImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.ProperPushforward
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Relative
import StacksCheckRecall

/-!
# Proper pushforward of cycles

In Situation 82.2.1, a proper morphism of good algebraic spaces over `B`
pushes `k`-cycles forward by the residue-weighted integral-image formula on
generators, extended linearly as `Hom.properPushforwardHom`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

section

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
   
variable (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
variable (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
variable (δ : Points B → ℤ) 
variable (f : X ⟶ Y)  (hf : f ≫ pY = pX) (k : ℤ)

section

variable [IsDecent Y] (Z : ClosedSubspace X) 

end

/- Definition 82.8.1 (2): The pushforward of a `k`-cycle `α = ∑ n_Z [Z]` is
the locally finite sum `f_* α = ∑ n_Z f_*[Z]`, encoded by the additive map
on `k`-cycles. Local finiteness is supplied by Lemma 82.7.5. -/

end

end AlgebraicGeometry.AlgebraicSpace.Hom
