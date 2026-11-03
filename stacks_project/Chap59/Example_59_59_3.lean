/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Field
public import ReasLib.FieldTheory.Galois.Cohomology.Vanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.UniqueFactorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Action ModuleCat
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.Small

universe u

noncomputable section

section Field

variable (K Ksep : Type u) [Field K] [Field Ksep]
  [Algebra K Ksep] [IsSepClosure K Ksep]

/- Example 59.59.3 (1): the geometric stalk of the constant `ZMod n` sheaf is the
constant discrete Galois module with trivial action. -/

/- Example 59.59.3 (2): the geometric stalk of `G_m` is `Ksepˣ` with its natural
Galois action, written additively. -/

/- Example 59.59.3 (3): the geometric stalk of `G_a` is the additive Galois module
on `Ksep`. -/

/- Example 59.59.3 (4): the geometric stalk of `mu_n` is the additive presentation of
`rootsOfUnity n Ksep` with its natural Galois action. -/

end Field

/- Example 59.59.3 (5): degree-zero étale cohomology of `G_m` is the additive
group of global units. -/

/- Example 59.59.3 (6): first étale cohomology of `G_m`, lifted to the Picard
group's universe, is the Picard group. -/

/- Example 59.59.3 (7): étale and Zariski cohomology of the additive structure
sheaf are isomorphic in every degree. -/

/- Example 59.59.3 (8): étale and Zariski cohomology agree for the sheaves
associated to a quasi-coherent module. -/

section Field

variable (K Ksep : Type u) [Field K] [Field Ksep]
  [Algebra K Ksep] [IsSepClosure K Ksep]

/- Example 59.59.3 (9): first derived-invariants cohomology of the absolute Galois
group with coefficients in `Ksepˣ` vanishes, i.e. Hilbert's theorem 90. -/

/- Example 59.59.3 (10): positive-degree derived-invariants Galois cohomology of the
additive module `Ksep` vanishes. -/

end Field

/- The Zariski degree-one units cohomology link in the Picard comparison. -/

variable (K : Type u) [Field K]

/- The Picard group of the spectrum of a field is trivial. -/

/- The positive-degree structure-module cohomology of the spectrum of a field vanishes. -/

end
