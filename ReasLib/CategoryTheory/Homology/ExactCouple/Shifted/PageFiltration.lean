/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.ExactCouple.Shifted
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Natural

/-!
# Closed-Form Filtrations for Shifted Exact Couples

This module expresses the cycle and boundary filtrations of the associated shifted spectral
sequence using the iterated translated outer maps of a shifted exact couple.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ShiftedExactCouple

section Basic

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {S T : C ≌ C}

/-- The source of the `r`-fold forward translated outer map, expressed through the shared
zero-based endofunctor iterate. -/
@[stacks 0AMJ "forward translated outer-map source"]
abbrev tAlphaSource (X : ShiftedExactCouple S T) (r : ℕ) : C :=
  (Endofunctor.iterate T.functor r).obj X.A

namespace TAlphaSource

end TAlphaSource

/-- The forward composite `Tα ≫ T²α ≫ ... ≫ Tʳα`, represented as the shared algebra fold of
`tAlpha` from its iterated `T`-translate to `A`. The zeroth iterate is the identity. -/
@[stacks 0AMJ "forward translated outer-map iterate"]
abbrev tAlphaIterate (X : ShiftedExactCouple S T) (r : ℕ) : X.tAlphaSource r ⟶ X.A :=
  Endofunctor.iterate.fold T.functor X.tAlpha r

namespace TAlphaIterate

end TAlphaIterate

/-- The target of the `r`-fold backward translated outer map, expressed through the shared
zero-based endofunctor iterate of `T.inverse`. -/
@[stacks 0AMJ "backward translated outer-map target"]
abbrev alphaTarget (X : ShiftedExactCouple S T) (r : ℕ) : C :=
  (Endofunctor.iterate T.inverse r).obj X.A

namespace AlphaTarget

end AlphaTarget

/-- The backward composite `α ≫ T⁻¹α ≫ ... ≫ T⁻ʳ⁺¹α`, represented as the shared coalgebra
unfold of `α` from `A` to its iterated `T⁻¹`-translate. The zeroth iterate is the identity. -/
@[stacks 0AMJ "backward translated outer-map iterate"]
abbrev alphaIterate (X : ShiftedExactCouple S T) (r : ℕ) : X.A ⟶ X.alphaTarget r :=
  Endofunctor.iterate.unfold T.inverse X.α r

namespace AlphaIterate

end AlphaIterate

end Basic

section Filtration

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : C ≌ C}

/-- The closed-form cycle subobject `f⁻¹(image (Tα ⋯ Tʳα))` on page `r + 1`. -/
@[stacks 0AMJ "shifted exact-couple cycle filtration"]
abbrev cyclesSubobject (X : ShiftedExactCouple S T) (r : ℕ) : Subobject X.E :=
  (Subobject.pullback X.f).obj (imageSubobject (X.tAlphaIterate r))

/-- The shifted closed-form boundary subobject `g(kernel (α ⋯ T⁻ʳ⁺¹α))` in `S E` on page
`r + 1`. This models `S B_{r+1}` directly, without choosing a transport of subobjects along `S`. -/
@[stacks 0AMJ "shifted exact-couple boundary filtration"]
abbrev shiftedBoundariesSubobject (X : ShiftedExactCouple S T) (r : ℕ) :
    Subobject (S.functor.obj X.E) :=
  imageSubobject ((kernelSubobject (X.alphaIterate r)).arrow ≫ X.g)

end Filtration

end ShiftedExactCouple
end CategoryTheory
