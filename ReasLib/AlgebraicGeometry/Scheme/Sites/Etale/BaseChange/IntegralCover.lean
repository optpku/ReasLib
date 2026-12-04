/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Condition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Integral morphisms and étale base change

This module re-exports integral morphisms and the properties of scheme
morphisms expressed on their underlying maps of points. It brings these
together with the setup for étale base change and higher direct images.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

end AlgebraicGeometry.Scheme.Etale.BaseChange

end

end
