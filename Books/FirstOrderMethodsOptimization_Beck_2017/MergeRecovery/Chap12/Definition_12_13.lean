import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_13
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import ReasLib.Analysis.Matrix.TotalVariation
import ReasLib.MergeRecovery.PrivateAccess

section

open scoped BigOperators

noncomputable section

section

open Matrix

variable {rows cols : ℕ}

local notation "Mmn" => Matrix (Fin rows) (Fin cols) ℝ
local notation "PixelIndex" => Fin rows × Fin cols

/- Definition 12.13 is `source-facing`: it introduces the two concrete matrix regularizers
`TV_I` and `TV_l1` used in two-dimensional total-variation denoising.

For this item, the public owner is the matrix-side total-variation functional itself, written as a
finite sum of site contributions with the textbook boundary convention absorbed into the site term.
The boundary extensions below are only internal bookkeeping for those site formulas, while the
derived API records the explicit textbook interior/boundary expansions used downstream by
Definitions 12.21 and 12.22. -/



-- Proof sketch: unfold `TV_I`; it is definitionally the finite sum of the isotropic site terms.
/- Evaluating `TV_I` rewrites it as the finite sum of the isotropic site contributions. -/
theorem isotropic_two_dimensional_total_variation_eq_sum_site_terms
    (x : Mmn) :
    TV_I x =
      ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij := rfl

-- Proof sketch: unfold `TV_I` and then split the site sum into interior, last-row, and
-- last-column contributions.
/- Expanding `TV_I` on a nonempty `(rows + 1) × (cols + 1)` matrix yields the textbook isotropic
two-dimensional total-variation formula in full. -/


-- Proof sketch: unfold `TV_l1`; it is definitionally the finite sum of the anisotropic site
-- terms.
/- Evaluating `TV_l1` rewrites it as the finite sum of the anisotropic site contributions. -/
theorem anisotropic_two_dimensional_total_variation_eq_sum_site_terms
    (x : Mmn) :
    TV_l1 x =
      ∑ ij : Fin rows × Fin cols,
        anisotropic_two_dimensional_total_variation_site_term x ij := rfl

-- Proof sketch: unfold `TV_l1` and then split the site sum into interior, last-row, and
-- last-column contributions.
/- Expanding `TV_l1` on a nonempty `(rows + 1) × (cols + 1)` matrix yields the textbook
anisotropic `ℓ¹`-based two-dimensional total-variation formula in full. -/
end
