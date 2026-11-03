/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedGlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.DerivedAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits

/-!
# Derived global sections for hypercoverings of an object

The canonical comparison on the localized ringed site is obtained from the
terminal-hypercovering comparison. Ambient derived modules enter through exact
derived restriction to the localized ringed site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering



variable (U : X) 
variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]

end RingedSite.Hypercovering
