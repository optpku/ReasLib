/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.Connection
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.Finiteness
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.Scheme.Modules.Kunneth
open SheafOfModules.RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

-- Local instance justification (defeq pin): the displayed exact-tensor comparison uses the ringed-site derived-category owner fixed by the relative page-one term.

section

variable {X Y S : Scheme.{u}}
variable {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} {sq : CommSq f a b (𝟙 S)}
variable [QuasiCompact f] [QuasiSeparated f] [Smooth f] [IsProper f]
variable [S.Over (Spec (CommRingCat.of (ULift.{u} ℚ)))]

variable (p : ℕ) (q : ℤ)

/- Remark 50.12.2 (1): relative de Rham cohomology is
`H^q(Rf_* Ω^•_{X/Y})`. -/

/- Remark 50.12.2 (2): proper smooth relative de Rham cohomology over a rational base is
finite locally free. -/

/- Remark 50.12.2 (3): flatness identifies the `E₁` term with
`Ω^p_{Y/S} ⊗_{𝒪_Y} H^q_{dR}(X/Y)`. -/

/- Remark 50.12.2 (4): the first-page differential gives
`d₁^{p,q} : Ω^p_{Y/S} ⊗ H^q_{dR}(X/Y) ⟶ Ω^{p+1}_{Y/S} ⊗ H^q_{dR}(X/Y)`. -/

/- Remark 50.12.2 (5): the Gauss-Manin connection is the degree-zero first-page differential
after the canonical inclusion by zero-forms. -/

/- Remark 50.12.2 (6): the Gauss-Manin connection satisfies the Leibniz law. -/

/- Remark 50.12.2 (7): the Gauss-Manin connection is integrable. -/

/- Remark 50.12.2 (8): the `d₁` row is the de Rham complex of the Gauss-Manin connection. -/

end

end AlgebraicGeometry.Scheme.DeRham
