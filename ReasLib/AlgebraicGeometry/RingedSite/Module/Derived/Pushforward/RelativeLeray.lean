/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Acyclic

/-!
# Relative Leray spectral sequences for module sheaves

This file owns the ringed-site specialization of the Grothendieck spectral sequence.  The
ordinary realization exposes the classical higher-direct-image targets, while `BoundedBelow`
retains the canonical derived-object formulation.  `Functorial` records one coherent choice of
ordinary realizations and maps, including the identity and composition laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom

namespace RelativeLeray

section OrdinaryTargets

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

end OrdinaryTargets

end RelativeLeray

section OrdinaryRealization

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

namespace RelativeLeray

namespace Map

end Map

end RelativeLeray

end OrdinaryRealization

namespace RelativeLeray

section Acyclicity

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

end Acyclicity

section OrdinaryExistence

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

end OrdinaryExistence

section BoundedBelow

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

namespace BoundedBelow

namespace Map

end Map

end BoundedBelow

end BoundedBelow

section BoundedBelowExistence

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

end BoundedBelowExistence

end RelativeLeray

end RingedSite.Hom
