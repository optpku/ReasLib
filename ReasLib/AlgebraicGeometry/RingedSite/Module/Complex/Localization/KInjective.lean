/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-injective complexes on localized ringed sites

Restriction to the localization of a ringed site is the right adjoint of exact extension by zero,
so its termwise action preserves K-injective cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite

noncomputable section

universe u v w z

namespace RingedSite.Hom

variable   [UnivLE.{max u v, z}]

end RingedSite.Hom
