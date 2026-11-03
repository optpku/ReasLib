/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.FiniteType
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.QuasiCompact.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Locality

/-!
# Quasi-compactness of relative projective spectra of algebraic spaces

Affine-étale section models express finite type over degree zero, generation by a finite
degree-one module, and a chartwise finite positive submodule condition with locally nilpotent
quotient. Each condition makes the canonical relative projective-spectrum morphism
quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
