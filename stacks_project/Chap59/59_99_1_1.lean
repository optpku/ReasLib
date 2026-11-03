/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace SmallToBig

/- 59.99.1.1: (f_big,* F)|S_etale = f_small,* (F|T_etale).
Restriction of the big étale direct image agrees with the small étale direct image
of the restriction. The displayed equality is realized by a canonical isomorphism
between the chosen sheaf presentations. -/

end SmallToBig
end AlgebraicGeometry.Scheme.Etale

end
