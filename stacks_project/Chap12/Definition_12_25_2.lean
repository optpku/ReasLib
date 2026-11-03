/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (F : FilteredComplex C) (E : CohomologicalSpectralSequence C 0)
variable (K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
variable [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
variable (f : K ⟶ L)

/- Definition 12.25.2 (1) [0131]: weak convergence of either double-complex spectral sequence
uses the filtered-complex comparison with the infinity page. -/

/- Definition 12.25.2 (2) [0131]: abutment additionally requires the induced cohomology
filtration to be separated and exhaustive. -/

/- Definition 12.25.2 (3) [0131]: convergence additionally records regularity and completeness
of the induced cohomology filtration. -/

/- The first and second spectral sequences use the two canonical filtered totals. -/

/- Double-complex morphisms act on both filtered totals without choosing spectral sequences. -/

