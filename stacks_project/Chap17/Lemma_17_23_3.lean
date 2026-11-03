/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator.Quotient.Stalk
import StacksCheckRecall

/-!
# Modules over quotient structure sheaves

The reusable owner works on an arbitrary ringed site. The generic quotient construction uses the
sectionwise predicate `IdealSheaf.IsAnnihilated I F`.
The ringed-space bridge identifies it with the source hypothesis `I ≤ Ann(F)` and exposes the
resulting quotient module without asking downstream users to unfold section ideals.
-/

@[expose] public section

open CategoryTheory

/- Lemma 17.23.3 (0H2K) (1): if `I ≤ Ann(F)`, then `F` carries its canonical module structure
over the genuine quotient sheaf `𝒪_X / I`. -/

/- The generic ringed-site owner packages the same construction using the sectionwise
`IdealSheaf.IsAnnihilated I F` predicate. -/

/- The quotient ring sheaf comes with its canonical locally surjective projection, whose kernel
is exactly `I`. -/

/- Lemma 17.23.3 (0H2K) (2): on stalks, the descended scalar action agrees with the usual module
structure over `𝒪_{X,x} / I_x`. -/

/- Taking a stalk of the genuine quotient sheaf gives the ordinary quotient by the image of the
ideal-sheaf stalk; this identification carries the sheaf projection and projected germs to the
ordinary quotient map. -/

/- The source hypothesis is canonically equivalent to the generic sectionwise condition, and can
be passed directly to the quotient-module constructor. -/

/- Quotienting by the full annihilator needs no separately supplied containment proof. -/

/- The formal-language version of containment in the annihilator and its pointwise ideal form. -/
#check @SheafOfModules.RingedSite.IdealSheaf.IsAnnihilated

/- The descended module has the original underlying additive sheaf, and the projected scalar
action is the original action. -/

/- The same compatibility is available together with the descended stalk object itself. -/

/- Before sheafification, the quotient action is already restriction-compatible and uniquely
determined on the fixed additive groups of sections. -/

