/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Cohomology
import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Product
import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.StandardCover
import ReasLib.AlgebraicGeometry.Scheme.Spec.BasicOpen.FaithfullyFlat
import StacksCheckRecall

@[expose] public section

universe u v

/- Remark 35.3.10 (1): if `f : Fin r → R` generates the unit ideal, then the
map `R →+* ∀ i, Localization.Away (f i)` is faithfully flat. -/

/- Remark 35.3.10 (2): the underlying `R`-module view of the source's degree-`p`
ring is `ModuleCat.of R (∀ i : Fin (p + 1) → Fin r,
LocalizedModule.Away (Product.denominator f i) R)`. -/

/- Remark 35.3.10 (3): the augmented principal-localization Čech complex has zero
cohomology in every degree when the family generates the unit ideal. -/

/- Remark 35.3.10 (4): quasi-coherent modules on affine opens are Čech-acyclic for
standard distinguished-open covers. -/

