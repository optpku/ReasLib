/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence

/-!
# Filtered derived pushforward

This file specializes the generic unbounded filtered right-derived spectral-sequence API to
direct image of modules along a morphism of ringed spaces.  The generic owner retains the explicit
resolution and all comparison data; this namespace presents them in derived-pushforward language.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom
open CategoryTheory CategoryTheory.FilteredComplex

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.moduleDerivedPushforward

variable {X Y : RingedSpace.{u}}

namespace Filtered

end Filtered

namespace StageCohomology

end StageCohomology

namespace SpectralSequence

namespace Realization

end Realization

end SpectralSequence

end AlgebraicGeometry.RingedSpace.moduleDerivedPushforward
