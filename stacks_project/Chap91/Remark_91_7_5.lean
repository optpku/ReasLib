/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Presentation
import StacksCheckRecall

/-!
# Polynomial presentations of square-zero relative ringed-space extensions

For f : X ⟶ S and an 𝒪_X-module 𝒢 as in Lemma 91.7.4, consider an extension
0 ⟶ 𝒢 ⟶ 𝒪_{X'} ⟶ 𝒪_X ⟶ 0 of f⁻¹𝒪_S-algebras. Choose a sheaf of sets 𝓔 and
a lift α' : 𝓔 ⟶ 𝒪_{X'} whose reduction is α : 𝓔 ⟶ 𝒪_X, such that polynomial
evaluation f⁻¹𝒪_S[𝓔] ⟶ 𝒪_X is surjective, with kernel 𝒥. Any sheaf of sets
surjecting onto 𝒪_{X'} suffices; its underlying sheaf with the identity lift
gives an explicit choice.

Then NL_{X/S} ≅ NL(α), where NL(α) is the two-term complex
𝒥/𝒥² ⟶ Ω_{f⁻¹𝒪_S[𝓔]/f⁻¹𝒪_S} ⊗_{f⁻¹𝒪_S[𝓔]} 𝒪_X, by Modules, Section 17.31
and Lemma 17.31.2. The canonical comparison goes from this presentation model
to NL_{X/S}; its inverse gives the displayed direction. The lift α' determines
f⁻¹𝒪_S[𝓔] ⟶ 𝒪_{X'}, hence a map 𝒥/𝒥² ⟶ 𝒢. Its class in
Ext¹_{𝒪_X}(NL(α), 𝒢) = Ext¹_{𝒪_X}(NL_{X/S}, 𝒢) is precisely the element
corresponding to the extension under the bijection of Lemma 91.7.4.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open TopologicalSpace
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

variable {S X : RingedSpace.{u}} {f : X ⟶ S} {G : X.Modules}

/- Remark 91.7.5 The conormal map induced by a lifted polynomial presentation
represents the square-zero extension under the canonical Ext¹ classification. -/

end Solution
end AlgebraicGeometry.RingedSpace.Thickening
