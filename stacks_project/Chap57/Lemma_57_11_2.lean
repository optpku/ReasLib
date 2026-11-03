/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.MatlisDuality
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry.SchemeOverField

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open DerivedCategory.DerivedTensor RingedSpace RingedSpace.ModuleDerived

/- Lemma 57.11.2: on a regular scheme of finite type over a field, a coherent module supported
at a closed point represents, on perfect derived modules, degree-zero derived global sections
after tensoring with a shifted coherent module whose stalk is its Matlis dual. -/

end AlgebraicGeometry.Scheme
