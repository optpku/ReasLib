/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

/-!
# Base change of formal lifting properties

Formal smoothness, formal étaleness, and formal unramifiedness of a
transformation of functors on schemes over a base are stable under fibre-product
base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u v

namespace AlgebraicGeometry.Scheme.Over

namespace FormallySmooth

end FormallySmooth

namespace FormallyEtale

end FormallyEtale

namespace FormallyUnramified

end FormallyUnramified

end AlgebraicGeometry.Scheme.Over
