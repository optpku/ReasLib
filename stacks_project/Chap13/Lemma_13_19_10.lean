/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Vanishing
import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Bounded
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

universe w v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P : ProjectiveMinus A} {K : CochainComplex A ℤ} (n : ℤ)
variable (hP : (P : CochainComplex A ℤ).IsStrictlyGE n)
variable (hK : ∀ i : ℤ, n ≤ i → IsZero (K.homology i))

/- Lemma 13.19.10 is the bounded-above termwise-projective specialization of the K-projective
vanishing API.  Its homotopy-category and derived-category conclusions are exposed separately. -/

section

variable [HasDerivedCategory.{w} A]

end

end CochainComplex
