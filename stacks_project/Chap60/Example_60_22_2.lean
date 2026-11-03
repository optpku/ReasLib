/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.AffineSpace

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline
open Crystalline.AffineSpace PadicPolynomial
open KaehlerDifferential.DeRham

/- Example 60.22.2. Crystalline cohomology of affine space over the prime field is
represented by the completed polynomial de Rham complex. -/

/- The class of η yields a copy of the p-adic field in crystalline H¹. -/

/- Polynomial presentation, canonical divided powers, and the completed envelope. -/

#check (PadicPolynomial.modP :
  ∀ (p r : ℕ) [Fact p.Prime],
    polynomialRing p r →ₐ[ℤ_[p]] coordinateRing p r)

/- The diagonal differential and the explicit completed forms on the affine line. -/

#check (PadicPolynomial.omegaPartial :
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ),
    term ℤ_[p] (polynomialRing p 1) 1)

#check (PadicPolynomial.etaPartial :
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ),
    term ℤ_[p] (polynomialRing p 1) 1)

#check (PadicPolynomial.etaRootPartial :
  ∀ (p : ℕ) [Fact p.Prime] (t N : ℕ),
    term ℤ_[p] (polynomialRing p 1) 1)

#check (PadicPolynomial.etaPrimitivePartial :
  ∀ (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (N : ℕ),
    polynomialRing p 1)

/- Canonical APIs for surjectivity, uniqueness of divided powers, and completion of maps. -/
section CanonicalReuse

variable (p r : ℕ) [Fact p.Prime]

#check (MvPolynomial.map_surjective
    (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (ZMod.ringHom_surjective PadicInt.toZMod) :
  Function.Surjective (PadicPolynomial.modP p r))

variable (n : ℕ)

end CanonicalReuse
