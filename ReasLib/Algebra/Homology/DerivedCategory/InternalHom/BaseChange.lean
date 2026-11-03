/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
public import ReasLib.RingTheory.Finiteness.Projective.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of canonical derived Hom models

The arbitrary ring-map theorem takes explicit identifications of the scalar-extended input models;
this is the representation-independent core.  Its pushout specialization derives those
identifications from bounded relative flatness and keeps the source ring square visible.  The
conclusions target the canonical `InternalHom.RHom.obj`; comparison with a selected ambient closed
structure belongs to the optional compatibility leaf.  Like the underlying scalar-extension model
owners, these source-facing comparisons currently use the standard same-universe module-category
presentation; the canonical `RHom` object itself is more general. Each comparison retains
the existing canonical `RHom` availability of its target coefficient ring.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace CochainComplex.HomComplex

variable {A B : Type u} [CommRing A] [CommRing B]

namespace ScalarExtension

/- Proof strategy: transport `hP` and `hF` with `CochainComplex.minus_map` and
`CochainComplex.plus_map`, use the finite-projective scalar-extension instances degreewise, then
apply `CochainComplex.HomComplex.ScalarExtension.comparison_isIso` and transport
`CochainComplex.ProjectiveMinus.representsRHom` through `eP` and `eF`. -/

end ScalarExtension

namespace DerivedExtension

/- Proof strategy: use the named counit isomorphism `hFσ` to establish the derived-extension
comparison for `F`, invoke the scalar-extension model theorem, and compose with that comparison. -/

end DerivedExtension

namespace Pushout

variable {R A R' A' : Type u}
variable [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
variable [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
variable [IsScalarTower R A A'] [IsScalarTower R R' A']
variable [hpush : Algebra.IsPushout R R' A A']
variable [Module.Flat R A]

include hpush

/- Proof strategy: specialize `DerivedExtension.representsRHom` to `algebraMap A A'`;
the pushout owner supplies the named derived-extension counit theorem, and the relative flatness
hypotheses provide the target model bounds. -/

/- Proof strategy: obtain `hFminus` and `hFplus` from
`(CochainComplex.bounded_iff (ModuleCat A) F).mp hF`, then call
`Pushout.representsRHom` with the same finite-projective source and flatness witness. -/

end Pushout

end CochainComplex.HomComplex
