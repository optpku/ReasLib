/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DescentData
namespace Pullback

variable {X X' S : Scheme.{u}}

/- Lemma 35.35.6: morphisms in both directions between schemes over `S` induce an
equivalence between their categories of descent data, whose forward functor is pullback. -/

end Pullback
end DescentData
end Scheme
end AlgebraicGeometry
