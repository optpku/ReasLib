/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.RingTheory.Localization.BasicOpen

/-!
# Sections on principal opens of an affine spectrum

The structure sheaf on `Spec R` identifies sections on `D(f)` with `R_f`.
This leaf records the concrete equivalence and its compatibility with
restriction between principal opens.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Spec.BasicOpen

set_option backward.isDefEq.respectTransparency.types false in
/-- Lemma 26.5.4: sections of the structure sheaf on `D(f)` are the
localization `R_f`. -/
@[stacks 01HV]
noncomputable def sectionsIso {R : CommRingCat.{u}} (f : R) :
    Localization.Away f ≃ₐ[R] Γ(Spec R, PrimeSpectrum.basicOpen f) :=
  IsLocalization.algEquiv (.powers f) _ _

namespace SectionsIso

set_option backward.isDefEq.respectTransparency.types false in
/-- The two scalar maps of the canonical principal-open sections isomorphism form an inverse
pair. This narrowly matching instance supports semilinear module comparisons. -/
@[stacks 01HV "principal-open sections scalar inverse pair"]
noncomputable instance homInvPair {R : CommRingCat.{u}} (f : R) :
    RingHomInvPair (sectionsIso (R := R) f).toRingEquiv.toRingHom
      (sectionsIso (R := R) f).symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv (sectionsIso (R := R) f).toRingEquiv

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse scalar map of the canonical principal-open sections isomorphism forms an inverse
pair with its forward map. -/
@[stacks 01HV "inverse principal-open sections scalar pair"]
noncomputable instance invHomInvPair {R : CommRingCat.{u}} (f : R) :
    RingHomInvPair (sectionsIso (R := R) f).symm.toRingEquiv.toRingHom
      (sectionsIso (R := R) f).toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (sectionsIso (R := R) f).toRingEquiv

end SectionsIso

end AlgebraicGeometry.Spec.BasicOpen
