/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent

/-!
# Derived Chern class imports for pullback

This module re-exports the envelope descent module for derived Chern
classes. That module collects imports on derived pullback and the
behavior of envelopes under base change.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace ChernClass
namespace Derived
namespace IsDefined

end IsDefined
end Derived
end ChernClass
end AlgebraicGeometry
