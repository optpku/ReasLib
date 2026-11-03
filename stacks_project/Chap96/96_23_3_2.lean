/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.SpectralSequence.Terminal
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf.Cech

noncomputable section

universe z w v u

/- 96.23.3.2 After `g⁻¹ h_x ⟶ ∗` is surjective on `X'_τ`, the Čech-to-cohomology
spectral sequence of Cohomology on Sites 079Z gives
`E₁^{p, q} = H^q(g⁻¹ h_{x,p}, g⁻¹ F) ⇒ H^{p+q}(X'_τ, g⁻¹ F)`, where `h_{x,p}` is
the `(p+1)`-fold product of the representable sheaf `h_x`. Instantiating with
site `J = X'_τ`, `K'` the underlying presheaf of `g⁻¹ h_x`, and coefficient sheaf
`F` in the role of `g⁻¹ F`, the first page is cohomology over the sheafified Čech
levels of the unique map `K' ⟶ ∗` and the abutment is global sheaf cohomology.
Exact inverse image preserves finite products, so the degree-`p` levels represent
`g⁻¹ h_{x,p}`, the `(p+1)`-fold products of `g⁻¹ h_x`. -/

