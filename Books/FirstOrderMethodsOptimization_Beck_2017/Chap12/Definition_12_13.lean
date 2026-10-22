module

public import ReasLib.Analysis.Matrix.TotalVariation

@[expose] public section

open scoped BigOperators

notation "TV_I" => isotropic_two_dimensional_total_variation
notation "TV_l1" => anisotropic_two_dimensional_total_variation

/- Definition 12.13: on an interior column, the right boundary extension advances to the next column. -/
#check (rightBoundaryExtension_castSucc :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols),
    rightBoundaryExtension x i (Fin.castSucc j) = x i j.succ)

/- The next-column entry of a real matrix, with the current entry used at the right boundary. -/
#check (rightBoundaryExtension :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols),
    ℝ)

/- The next-row entry of a real matrix, with the current entry used at the bottom boundary. -/
#check (downBoundaryExtension :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols),
    ℝ)

/- At the last column, the right boundary extension fixes the current entry. -/
#check (rightBoundaryExtension_last :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows),
    rightBoundaryExtension x i (Fin.last cols) = x i (Fin.last cols))

/- At an interior row, the downward boundary extension evaluates the next row. -/
#check (downBoundaryExtension_castSucc :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols),
    downBoundaryExtension x (Fin.castSucc i) j = x i.succ j)

/- At the last row, the downward boundary extension fixes the current entry. -/
#check (downBoundaryExtension_last :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (j : Fin cols),
    downBoundaryExtension x (Fin.last rows) j = x (Fin.last rows) j)

/- The Euclidean norm of the horizontal and vertical forward differences at a matrix entry,
with a zero difference at the right and bottom boundaries. -/
#check (isotropic_two_dimensional_total_variation_site_term :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ) (ij : Fin rows × Fin cols),
    ℝ)

/- The sum of the absolute horizontal and vertical forward differences at a matrix entry,
with a zero difference at the right and bottom boundaries. -/
#check (anisotropic_two_dimensional_total_variation_site_term :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ) (ij : Fin rows × Fin cols),
    ℝ)

/- At an interior matrix entry, the isotropic site term is the square root of the sum
of squared horizontal and vertical forward differences. -/
#check (isotropic_site_term_castSucc_castSucc :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols),
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
        (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)))

/- On the last row, the isotropic site term is the absolute horizontal forward difference. -/
#check (isotropic_site_term_last_row :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols),
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ|)

/- On the last column, the isotropic site term is the absolute vertical forward difference. -/
#check (isotropic_site_term_last_col :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows),
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|)

/- The isotropic site term at the bottom-right corner is zero. -/
#check (isotropic_site_term_last_last :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ),
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0)

/- At an interior matrix entry, the anisotropic site term is the sum of the absolute
horizontal and vertical forward differences. -/
#check (anisotropic_site_term_castSucc_castSucc :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols),
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
        |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|))

/- On the last row, the anisotropic site term is the absolute horizontal forward difference. -/
#check (anisotropic_site_term_last_row :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols),
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ|)

/- On the last column, the anisotropic site term is the absolute vertical forward difference. -/
#check (anisotropic_site_term_last_col :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows),
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|)

/- The anisotropic site term at the bottom-right corner is zero. -/
#check (anisotropic_site_term_last_last :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ),
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0)

/- Definition 12.13 (1): The isotropic total variation of a real matrix is the sum of its site contributions. -/
#check (isotropic_two_dimensional_total_variation :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    ℝ)

/- The isotropic total variation evaluates to the finite sum of its site contributions. -/
#check (isotropic_two_dimensional_total_variation_apply :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    TV_I x =
      ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij)

/- The isotropic total variation of a matrix with no rows is zero. -/
#check (isotropic_two_dimensional_total_variation_zero_rows :
    ∀ {cols : ℕ} (x : Matrix (Fin 0) (Fin cols) ℝ),
    TV_I x = 0)

/- The isotropic total variation of a matrix with no columns is zero. -/
#check (isotropic_two_dimensional_total_variation_zero_cols :
    ∀ {rows : ℕ} (x : Matrix (Fin rows) (Fin 0) ℝ),
    TV_I x = 0)

/- isotropic_two_dimensional_total_variation_eq_sum_site_terms: the site-sum equality is provided by the canonical apply theorem. -/
#check (isotropic_two_dimensional_total_variation_apply :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    TV_I x =
      ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij)

/- For a matrix with successor-sized dimensions, the isotropic total variation is the sum
of the interior, last-row, and last-column contributions. -/
#check (isotropic_two_dimensional_total_variation_formula :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ),
    TV_I x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|)

/- Definition 12.13 (2): The anisotropic total variation of a real matrix is the sum of its site contributions. -/
#check (anisotropic_two_dimensional_total_variation :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    ℝ)

/- The anisotropic total variation evaluates to the finite sum of its site contributions. -/
#check (anisotropic_two_dimensional_total_variation_apply :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    TV_l1 x =
      ∑ ij : Fin rows × Fin cols, anisotropic_two_dimensional_total_variation_site_term x ij)

/- The anisotropic total variation of a matrix with no rows is zero. -/
#check (anisotropic_two_dimensional_total_variation_zero_rows :
    ∀ {cols : ℕ} (x : Matrix (Fin 0) (Fin cols) ℝ),
    TV_l1 x = 0)

/- The anisotropic total variation of a matrix with no columns is zero. -/
#check (anisotropic_two_dimensional_total_variation_zero_cols :
    ∀ {rows : ℕ} (x : Matrix (Fin rows) (Fin 0) ℝ),
    TV_l1 x = 0)

/- anisotropic_two_dimensional_total_variation_eq_sum_site_terms: the site-sum equality is provided by the canonical apply theorem. -/
#check (anisotropic_two_dimensional_total_variation_apply :
    ∀ {rows cols : ℕ} (x : Matrix (Fin rows) (Fin cols) ℝ),
    TV_l1 x =
      ∑ ij : Fin rows × Fin cols,
        anisotropic_two_dimensional_total_variation_site_term x ij)

/- For a matrix with successor-sized dimensions, the anisotropic total variation is the sum
of the interior, last-row, and last-column contributions. -/
#check (anisotropic_two_dimensional_total_variation_formula :
    ∀ {rows cols : ℕ} (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ),
    TV_l1 x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|)
