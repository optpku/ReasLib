/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.HodgeCup

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open Scheme.Hom
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DeRham
namespace Gysin

variable {Z X S : Scheme.{u}}

/- Lemma 50.23.9: if X → S is smooth and i : Z → X is a Koszul-regular closed immersion of
conormal rank c as in Lemma 50.23.3, then for α in H^q(X, Ω^p_{X/S}) one has
γ^{p,q}(α|_Z) = α ∪ γ^{0,0}(1) in H^{q+c}(X, Ω^{p+c}_{X/S}). -/

end Gysin
end DeRham
end Scheme
end AlgebraicGeometry

end
