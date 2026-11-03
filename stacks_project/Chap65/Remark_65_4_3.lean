/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Monomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompactImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Surjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyClosed
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallySubmersive
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Unramified
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

/- Of the properties in Remark 65.4.1 that are stable under base change, the
following are fpqc local on the base (and a fortiori fppf local on the base). -/

/- Remark 65.4.3 (1): closed, open, and quasi-compact immersions. -/

/- Remark 65.4.3 (2): quasi-compact morphisms. -/

/- Remark 65.4.3 (3): universally closed morphisms. -/

/- Remark 65.4.3 (4): separated and quasi-separated morphisms. -/

/- Remark 65.4.3 (5): monomorphisms. -/

/- Remark 65.4.3 (6): surjective morphisms. -/

/- Remark 65.4.3 (7): universally injective morphisms. -/

/- Remark 65.4.3 (8): affine morphisms. -/

/- Remark 65.4.3 (9): quasi-affine morphisms. -/

/- Remark 65.4.3 (10): locally of finite type, and of finite type. -/

/- Remark 65.4.3 (11): locally quasi-finite, and quasi-finite. -/

/- Remark 65.4.3 (12): locally of finite presentation, and of finite presentation. -/

/- Remark 65.4.3 (13): locally of finite type of relative dimension d. -/

/- Remark 65.4.3 (14): universally open morphisms. -/

/- Remark 65.4.3 (15): flat morphisms. -/

/- Remark 65.4.3 (16): syntomic morphisms. -/

/- Remark 65.4.3 (17): smooth morphisms. -/

/- Remark 65.4.3 (18): unramified and G-unramified morphisms. -/

/- Remark 65.4.3 (19): étale morphisms. -/

/- Remark 65.4.3 (20): proper morphisms. -/

/- Remark 65.4.3 (21): finite or integral morphisms. -/

/- Remark 65.4.3 (22): finite locally free morphisms. -/

/- Remark 65.4.3 (23): universally submersive morphisms. -/

/- Remark 65.4.3 (24): universal homeomorphisms. -/

/- Remark 65.4.3 (25): a general immersion may fail to be fpqc local on the base,
but is fppf local on the base. -/

