/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
import Mathlib.AlgebraicGeometry.Noetherian
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/- Lemma 30.9.2 (01Y0) (1): the kernel of a morphism between coherent modules on a locally
Noetherian scheme is coherent. -/

/- Lemma 30.9.2 (01Y0) (2): the cokernel of a morphism between coherent modules on a locally
Noetherian scheme is coherent. -/

/- Lemma 30.9.2 (01Y0) (3): in a short exact sequence of modules on a locally Noetherian
scheme, coherence of the outer terms implies coherence of the middle term. -/

/- Lemma 30.9.2 (01Y0) (4): coherent modules on a locally Noetherian scheme form an abelian
category. -/

end AlgebraicGeometry.Scheme.Modules
