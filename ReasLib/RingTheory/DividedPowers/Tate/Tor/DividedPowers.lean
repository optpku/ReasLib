/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Counit
public import Mathlib.Algebra.Homology.SingleHomology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Composition
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Representative
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Transport
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor.HomologicalComplex
public import Mathlib.CategoryTheory.Monoidal.Tor
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.RingTheory.DividedPowers.Tate

/-!
# Divided powers on Tor from a Tate model

An explicit Tate resolution of the second algebra, a flat coefficient cover of the first
algebra, and supplied base-change models determine divided powers on the restricted model
homology.  Transport through the canonical degreewise homology--Tor equivalence puts the full
strictly graded-commutative algebra and divided-power structure on Mathlib's `Tor` objects.

The construction is explicit non-Prop data.  Separate theorems state independence of the
coefficient cover, the supplied base-change models, and the Tate resolution.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v x

namespace TateResolution.Tor

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

/-- The canonical degree-`n` Mathlib Tor module for the two `R`-algebras `S` and `T`. -/
@[stacks 09PQ "canonical Tor module underlying the Tate comparison"]
abbrev object (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (n : ℕ) : ModuleCat R :=
  ((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R S)).obj
    (ModuleCat.of R T)

variable {J : Type v} {pi0 : MvPolynomial J R →ₐ[R] T}

section Construction

variable {P : Type u} [CommRing P] [Algebra R P]

end Construction

section Independence

variable {P Q : Type u} [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q]

variable {K : Type x} {pi0' : MvPolynomial K R →ₐ[R] T}

end Independence

namespace Polynomial

/-- The canonical polynomial coefficient cover used to construct Tor divided powers. -/
@[stacks 09PQ "polynomial coefficient cover for Tor divided powers"]
abbrev cover (R S : Type u) [CommRing R] [CommRing S] : Type u :=
  MvPolynomial S R

/-- The canonical polynomial cover maps the variable indexed by `s : S` to `s`. -/
@[stacks 09PQ "polynomial coefficient cover map for Tor divided powers"]
noncomputable def coverMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    cover R S →ₐ[R] S :=
  MvPolynomial.ACounit R S

end Polynomial

namespace Polynomial

end Polynomial

namespace IsCanonical

end IsCanonical

end TateResolution.Tor
