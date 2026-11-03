/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Acyclic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Leray spectral sequences for modules on ringed sites

The root owner is the canonical Grothendieck spectral sequence for direct image followed by
global sections.  Its second page and abutment retain the representation-independent generic
targets.  The `Ext` namespace and the global-abutment comparison expose the textbook
presentations only as isomorphism properties, so no noncanonical comparison is hidden in the
core data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe z uX vX uY vY w

namespace RingedSite.Hom

section Realization

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

namespace Leray

namespace Map

end Map

end Leray

end Realization

namespace Leray

section Acyclicity

variable [UnivLE.{max uY vY, z}]

end Acyclicity

section GlobalAbutment

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end GlobalAbutment

namespace Ext

section PageTwo

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end PageTwo

end Ext

end Leray

end RingedSite.Hom

end
