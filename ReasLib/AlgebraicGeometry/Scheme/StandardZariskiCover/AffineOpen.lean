/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover

/-!
# Standard Zariski covers of affine opens

This leaf gives ambient-scheme views of the ring-level standard-cover owner
for the section ring of an affine open. It is independent of a choice of site
or Grothendieck topology.
-/

@[expose] public section

open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

namespace StandardZariskiCover

/-- A finite distinguished-open cover of one affine open, with arbitrary finite index type and
  ring-level data owned by `PrimeSpectrum.StandardOpenCoverOf`. -/
@[stacks 020T "standard cover of an affine open"]
abbrev OnAffineOpen (S : Scheme.{u}) (U : S.affineOpens) :
    Type (max u (v + 1)) :=
  PrimeSpectrum.StandardOpenCoverOf.{u, v} (1 : Γ(S, U))

namespace OnAffineOpen

variable {S : Scheme.{u}} {U : S.affineOpens}

/-- The finite index type of an affine-open standard Zariski cover. -/
@[stacks 020T "affine-open standard cover index"]
abbrev index (𝒰 : StandardZariskiCover.OnAffineOpen.{u, v} S U) : Type v :=
  PrimeSpectrum.StandardOpenCoverOf.index 𝒰

/-- The family of distinguished opens underlying an affine-open standard
Zariski cover. -/
@[stacks 020T "affine-open standard cover family"]
def opens (𝒰 : StandardZariskiCover.OnAffineOpen.{u, v} S U) : 𝒰.index → S.Opens :=
  fun i ↦ S.basicOpen (𝒰.generator i)

/-- The `i`-th distinguished open of an affine-open standard Zariski cover,
packaged as an affine open of the ambient scheme. -/
@[stacks 020T "affine-open member of a standard Zariski cover"]
def affineOpen (𝒰 : StandardZariskiCover.OnAffineOpen.{u, v} S U)
    (i : 𝒰.index) : S.affineOpens :=
  S.affineBasicOpen (𝒰.generator i)

end OnAffineOpen

end StandardZariskiCover

end AlgebraicGeometry.Scheme
