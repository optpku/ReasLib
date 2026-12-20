/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine open covers of fibre products

This leaf packages the standard two-stage refinement of an affine open cover
of the base of a fibre product.  It is independent of any particular
application of the fibre product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme.Pullback

universe u

variable {S X Y : Scheme.{u}}

/-- The open cover of `X ×_S Y` whose members are the fibre-product charts obtained from an
affine open cover of `S` and affine open covers of its inverse images in `X` and `Y`. -/
@[simps! I₀ X f, stacks 01JS "explicit affine-chart cover of a fibre product"]
def openCover
    (f : X ⟶ S) (g : Y ⟶ S) (𝒰 : S.AffineOpenCover)
    (𝒱 : ∀ i : 𝒰.I₀, ((𝒰.openCover.pullback₁ f).X i).AffineOpenCover)
    (𝒲 : ∀ i : 𝒰.I₀, ((𝒰.openCover.pullback₁ g).X i).AffineOpenCover) :
    (pullback f g).OpenCover :=
  (openCoverOfBase 𝒰.openCover f g).bind fun i ↦
    openCoverOfLeftRight
      (𝒱 i).openCover
      (𝒲 i).openCover
      (𝒰.openCover.pullbackHom f i)
      (𝒰.openCover.pullbackHom g i)

end Scheme.Pullback
end AlgebraicGeometry
