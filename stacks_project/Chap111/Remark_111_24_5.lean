/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Spectrum.Prime.LocalizationSubalgebraImage
public import ReasLib.RingTheory.Spectrum.Prime.IncidenceImage
public import ReasLib.RingTheory.Spectrum.Prime.CuspParametrization
public import ReasLib.RingTheory.Spectrum.Prime.FermatCubicImage

@[expose] public section

open MvPolynomial PrimeSpectrum

universe u

/- Remark 111.24.5: finding the image as above is usually done by elimination theory.
This remark is not a new theorem and is not Chevalley. The preceding images are the
image of `D(f)` for `f = a0 + ⋯ + ar x^r` in `A[x]` (exercise-image, tag 0FKE) and
the four maps into `Spec(k[x, y])` (exercise-images, tag 02DZ).
Image of `Spec(k[x, yx⁻¹]) ⟶ Spec(k[x, y])`. -/

-- Image of `Spec(k[x, y, a, b] / (ax - by - 1)) ⟶ Spec(k[x, y])`.

-- Image of the cusp map `Spec(k[t, 1 / (t - 1)]) ⟶ Spec(k[x, y])`.

-- Image of the Fermat map `Spec(ℂ[s, t] / (s³ + t³ - 1)) ⟶ Spec(ℂ[x, y])`.

