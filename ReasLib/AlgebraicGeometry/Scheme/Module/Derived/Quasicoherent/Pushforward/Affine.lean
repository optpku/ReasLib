/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Acyclic
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward

/-!
# Derived pushforward along an affine morphism

Derived direct image along the canonical morphism to the pushed-forward structure sheaf is an
equivalence on derived modules with quasicoherent cohomology. Its composite with restriction of
scalars agrees with ordinary derived pushforward.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X S : Scheme.{u}}

namespace affinePushforwardToPushforwardStructure

end affinePushforwardToPushforwardStructure

namespace affinePushforwardToPushforwardStructure

end affinePushforwardToPushforwardStructure

namespace pushforwardCohomologyIn

end pushforwardCohomologyIn

end AlgebraicGeometry.Scheme.DerivedQCoh
