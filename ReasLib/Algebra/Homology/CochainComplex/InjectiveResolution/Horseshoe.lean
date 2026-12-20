/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Horseshoe

/-!
# Horseshoes for injective resolutions of cochain complexes

This file specializes the property-indexed bounded-below horseshoe to injective objects.  The
neutral owner supplies the resolving row, its comparison, the middle resolution, and its maps;
this leaf retains the injective names and the existence theorems that require enough injectives.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.InjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An injective horseshoe is the property-indexed bounded-below horseshoe specialized to
injective objects. -/
@[stacks 013T]
abbrev Horseshoe (S : ShortComplex (CochainComplex A ℤ))
    (I : InjectiveResolution S.X₁) :=
  Plus.TermsIn.QuasiIsoTo.Horseshoe S I

namespace Horseshoe

variable {S : ShortComplex (CochainComplex A ℤ)}
  {I : InjectiveResolution S.X₁}

/-- Construct an injective horseshoe from its explicit resolving row and comparison data. -/
def mk (sourceShortExact : S.ShortExact)
    (rightResolution : InjectiveResolution S.X₃) (middle : InjectivePlus A)
    (f : I.model ⟶ middle) (g : middle ⟶ rightResolution.model)
    (zero : f ≫ g = 0)
    (comparison : S ⟶ (ShortComplex.mk f g zero).map (InjectivePlus.ι A))
    (comparison_left : comparison.τ₁ = I.ι)
    (comparison_right : comparison.τ₃ = rightResolution.ι)
    (shortExact : ((ShortComplex.mk f g zero).map (InjectivePlus.ι A)).ShortExact) :
    Horseshoe S I where
  sourceShortExact := sourceShortExact
  rightResolution := rightResolution
  middle := middle
  f := f
  g := g
  zero := zero
  comparison := comparison
  comparison_left := comparison_left
  comparison_right := comparison_right
  shortExact := shortExact

/-- The short exact resolving row of bounded-below termwise-injective complexes in a horseshoe. -/
abbrev row (H : Horseshoe S I) : ShortComplex (InjectivePlus A) :=
  Plus.TermsIn.QuasiIsoTo.Horseshoe.row H

/-- The named resolving row remains short exact after forgetting to cochain complexes. -/
theorem row_shortExact (H : Horseshoe S I) :
    (H.row.map (InjectivePlus.ι A)).ShortExact := H.shortExact

/-- The left object of the resolving row is the prescribed injective model. -/
@[simp]
theorem row_X₁ (H : Horseshoe S I) : H.row.X₁ = I.model :=
  rfl

/-- The middle object of the resolving row is the horseshoe middle model. -/
@[simp]
theorem row_X₂ (H : Horseshoe S I) : H.row.X₂ = H.middle :=
  rfl

/-- The right object of the resolving row is the chosen right injective model. -/
@[simp]
theorem row_X₃ (H : Horseshoe S I) : H.row.X₃ = H.rightResolution.model :=
  rfl

/-- The left arrow of the resolving row is the horseshoe left model morphism. -/
@[simp]
theorem row_f (H : Horseshoe S I) : H.row.f = H.f :=
  rfl

/-- The right arrow of the resolving row is the horseshoe right model morphism. -/
@[simp]
theorem row_g (H : Horseshoe S I) : H.row.g = H.g :=
  rfl

/-- The comparison from the source row to the resolving row, expressed through `row`. -/
abbrev rowComparison (H : Horseshoe S I) : S ⟶ H.row.map (InjectivePlus.ι A) :=
  Plus.TermsIn.QuasiIsoTo.Horseshoe.rowComparison H

/-- The middle component of the comparison carried by a horseshoe. -/
abbrev middleComparison (H : Horseshoe S I) : S.X₂ ⟶ H.middle :=
  Plus.TermsIn.QuasiIsoTo.Horseshoe.middleComparison H

/-- The left component of the row comparison is the prescribed resolution comparison. -/
@[simp]
theorem rowComparison_τ₁ (H : Horseshoe S I) : H.rowComparison.τ₁ = I.ι :=
  H.comparison_left

/-- The middle component of the row comparison is the horseshoe middle comparison. -/
@[simp]
theorem rowComparison_τ₂ (H : Horseshoe S I) :
    H.rowComparison.τ₂ = H.middleComparison :=
  rfl

/-- The right component of the row comparison is the chosen right resolution comparison. -/
@[simp]
theorem rowComparison_τ₃ (H : Horseshoe S I) :
    H.rowComparison.τ₃ = H.rightResolution.ι :=
  H.comparison_right

/-- The left comparison in a horseshoe is a quasi-isomorphism. -/
theorem leftComparison_quasiIso (H : Horseshoe S I) :
    QuasiIso H.comparison.τ₁ := by
  rw [H.comparison_left]
  exact I.hw

/-- The right comparison in a horseshoe is a quasi-isomorphism. -/
theorem rightComparison_quasiIso (H : Horseshoe S I) :
    QuasiIso H.comparison.τ₃ := by
  rw [H.comparison_right]
  exact H.rightResolution.hw

/-- The middle comparison in a horseshoe is a quasi-isomorphism, by the four lemmas applied to
the long exact homology sequences of its two short exact rows. -/
theorem middleComparison_quasiIso (H : Horseshoe S I) :
    QuasiIso H.middleComparison := by
  have h₁ := H.leftComparison_quasiIso
  have h₃ := H.rightComparison_quasiIso
  change QuasiIso H.comparison.τ₂
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap H.comparison.τ₂ n) := by
    apply Abelian.mono_of_epi_of_mono_of_mono'' (k := 2) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        H.sourceShortExact (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        H.shortExact (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ H.comparison
        H.sourceShortExact H.shortExact (n - 1) n (by simp))
      2 3 4 5 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₃ (n - 1))
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₁ n)
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₃ n)
      infer_instance
  have he : Epi (HomologicalComplex.homologyMap H.comparison.τ₂ n) := by
    apply Abelian.epi_of_epi_of_epi_of_mono'' (k := 0) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        H.sourceShortExact n (n + 1) (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        H.shortExact n (n + 1) (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ H.comparison
        H.sourceShortExact H.shortExact n (n + 1) (by simp))
      0 1 2 3 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₁ n)
      infer_instance
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₃ n)
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₁ (n + 1))
      infer_instance
  exact isIso_of_mono_of_epi _

attribute [instance] leftComparison_quasiIso rightComparison_quasiIso
  middleComparison_quasiIso

end Horseshoe

end CochainComplex.InjectiveResolution
