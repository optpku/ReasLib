/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject.AddCommGrp
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf ComplexShape Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.DeRham AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

noncomputable section

universe u

/- Remark 50.9.3 (1): for `i > 0`, `Ωⁱ_[X/S,log]` is the least additive subsheaf of
`Ωⁱ_[X/S]` containing every local form `dlog(u₁) ∧ ⋯ ∧ dlog(uᵢ)`. -/

/- Remark 50.9.3 (2): `Ω⁰_[X/S,log]` is the image of the constant-integer morphism
`ℤ ⟶ 𝒶_X`. -/

/- Remark 50.9.3 (3): closedness under the differential gives the canonical morphism
`Ωⁱ_[X/S,log][-i] ⟶ Ωᵈᴿ[X/S]`. -/

/- Remark 50.9.3 (4): logarithmic forms have canonical biadditive wedge products in every
pair of degrees. -/

/- Remark 50.9.3 (5): after the logarithmic-subsheaf inclusion, logarithmic wedge products
agree with the ambient de Rham wedge from (50.4.0.1). -/

/- Remark 50.9.3 (6): logarithmic wedge products are compatible with the single-degree maps
`Ωⁱ_[X/S,log][-i] ⟶ Ωᵈᴿ[X/S]`. -/

/- Remark 50.9.3 (7): an invertible `𝒶_X`-module has a canonical logarithmic first Chern
class in `H¹(X, Ω¹_[X/S,log])`. -/

/- Remark 50.9.3 (8): the comparison with truncated de Rham cohomology sends the logarithmic
first Chern class to `γ₁`. -/

/- Remark 50.9.3 (9): the comparison with relative de Rham cohomology sends the logarithmic
first Chern class to `c₁ᵈᴿ`. -/

/- Remark 50.9.3 (10): inclusion into all relative one-forms sends the logarithmic first Chern
class to `c₁ʰᵒᵈᵍᵉ`. -/

/- Remark 50.9.3 (11): logarithmic first Chern classes are natural under pullback along a
commutative square of schemes. -/

