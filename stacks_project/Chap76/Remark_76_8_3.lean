/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DoubledAffineLine
import StacksCheckRecall

/-!
# Universal homeomorphisms need not be representable, nor induce étale-site equivalences

Remark 76.8.3 records the affine-line-with-zero-doubled counterexample.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 76.8.3: the universal homeomorphism of the affine-line involution space is not relatively representable. -/

/- Remark 76.8.3: pullback along a universal homeomorphism need not induce an equivalence of spaces-étale sites. -/

namespace DoubledAffineLine

/- Remark 76.8.3: the doubled affine line and its base scheme. -/
@[stacks 05ZI] #check
  (AlgebraicGeometry.AlgebraicSpace.DoubledAffineLine.base :
    ∀ (k : Type u) [Field k], Scheme.{u})

/- Remark 76.8.3: the doubled affine-line chart compatibility and cover. -/

@[stacks 05ZI] #check
  (AlgebraicGeometry.AlgebraicSpace.DoubledAffineLine.chartCoproduct :
    ∀ (k : Type u) [Field k], Over (base k))

/- Remark 76.8.3: the glued atlas morphism and its chart restrictions. -/

/- Remark 76.8.3: finite étale and finite locally free properties of the cover. -/

/- Remark 76.8.3: the involution-space morphism to the affine line is universally homeomorphic. -/

end DoubledAffineLine
end AlgebraicGeometry.AlgebraicSpace
