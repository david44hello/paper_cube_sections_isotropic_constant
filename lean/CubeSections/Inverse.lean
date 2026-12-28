-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter
open scoped BigOperators Topology

namespace CubeSections.Inverse

private lemma square_le_square_aux {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have hp : 0 ≤ (y - x) * (y + x) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  nlinarith only [hp]

theorem absorb {m M J δ : ℝ} (hm : 0 ≤ m) (hm' : m < 1/2) (hδ : 0 ≤ δ)
    (hJ : J ≤ 2 * (Real.sqrt M + Real.sqrt δ / 2)^2)
    (hM : Real.sqrt M ≤ 1.5 * Real.sqrt δ + Real.sqrt (m * J)) :
    Real.sqrt M ≤ 2 / (1 - Real.sqrt (2*m)) * Real.sqrt δ ∧
    J ≤ 2 * (2 / (1 - Real.sqrt (2*m)) + 1/2)^2 * δ := by
  have hm2 : 0 ≤ 2 * m := by positivity
  have hr_sq : (Real.sqrt (2 * m)) ^ 2 = 2 * m :=
    Real.sq_sqrt hm2
  have hr : Real.sqrt (2 * m) < 1 := by
    nlinarith only [hm', hr_sq, sq_nonneg (Real.sqrt (2 * m) - 1)]
  have hden : 0 < 1 - Real.sqrt (2 * m) :=
    sub_pos.mpr hr
  have hb : 0 ≤ Real.sqrt M + Real.sqrt δ / 2 := by
    positivity
  have hsmall :
      Real.sqrt (m * J) ≤
        Real.sqrt (2 * m) * (Real.sqrt M + Real.sqrt δ / 2) := by
    calc
      Real.sqrt (m * J) ≤
          Real.sqrt ((2 * m) * (Real.sqrt M + Real.sqrt δ / 2) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc
          m * J ≤ m * (2 * (Real.sqrt M + Real.sqrt δ / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hJ hm
          _ = (2 * m) * (Real.sqrt M + Real.sqrt δ / 2) ^ 2 := by
            ring
      _ = Real.sqrt (2 * m) * (Real.sqrt M + Real.sqrt δ / 2) := by
        rw [Real.sqrt_mul hm2, Real.sqrt_sq hb]
  have hrt : Real.sqrt (2 * m) * Real.sqrt δ ≤ Real.sqrt δ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_of_lt hr) (Real.sqrt_nonneg δ)
  have hlin :
      Real.sqrt M * (1 - Real.sqrt (2 * m)) ≤ 2 * Real.sqrt δ := by
    nlinarith only [hM, hsmall, hrt]
  have hfirst :
      Real.sqrt M ≤ 2 / (1 - Real.sqrt (2 * m)) * Real.sqrt δ := by
    calc
      Real.sqrt M ≤ (2 * Real.sqrt δ) / (1 - Real.sqrt (2 * m)) :=
        (le_div_iff₀ hden).2 hlin
      _ = 2 / (1 - Real.sqrt (2 * m)) * Real.sqrt δ := by
        ring
  have hsum :
      Real.sqrt M + Real.sqrt δ / 2 ≤
        (2 / (1 - Real.sqrt (2 * m)) + 1 / 2) * Real.sqrt δ := by
    nlinarith only [hfirst]
  refine ⟨hfirst, ?_⟩
  calc
    J ≤ 2 * (Real.sqrt M + Real.sqrt δ / 2) ^ 2 := hJ
    _ ≤ 2 * ((2 / (1 - Real.sqrt (2 * m)) + 1 / 2) * Real.sqrt δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (square_le_square_aux hb hsum) (by norm_num)
    _ = 2 * (2 / (1 - Real.sqrt (2 * m)) + 1 / 2) ^ 2 * δ := by
      rw [mul_pow, Real.sq_sqrt hδ]
      ring

theorem exceptional_inertia {M k δ a D Z : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hM' : Real.sqrt M ≤ a * Real.sqrt δ)
    (hZ : |Z| ≤ Real.sqrt (3.6*k) * Real.sqrt M)
    (hD : |D - 2 * Z - 0.4 * k| ≤ 0.9 * M) :
    |D - 0.4 * k| ≤ 0.9 * a^2 * δ + 3.8 * a * Real.sqrt (k*δ) := by
  have hMb : M ≤ a ^ 2 * δ := by
    simpa only [mul_pow, Real.sq_sqrt hM, Real.sq_sqrt hδ] using
      square_le_square_aux (Real.sqrt_nonneg M) hM'
  have hs36 : (Real.sqrt (3.6 : ℝ)) ^ 2 = (3.6 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have h36 : Real.sqrt (3.6 : ℝ) ≤ 1.9 := by
    nlinarith only [hs36, sq_nonneg (Real.sqrt (3.6 : ℝ) - 1.9)]
  have hroot :
      Real.sqrt (3.6 * k) * Real.sqrt δ ≤ 1.9 * Real.sqrt (k * δ) := by
    calc
      Real.sqrt (3.6 * k) * Real.sqrt δ =
          Real.sqrt (3.6 : ℝ) * Real.sqrt (k * δ) := by
        rw [Real.sqrt_mul (show 0 ≤ (3.6 : ℝ) by norm_num), Real.sqrt_mul hk]
        ring
      _ ≤ 1.9 * Real.sqrt (k * δ) :=
        mul_le_mul_of_nonneg_right h36 (Real.sqrt_nonneg (k * δ))
  have hZb : |Z| ≤ 1.9 * a * Real.sqrt (k * δ) := by
    calc
      |Z| ≤ Real.sqrt (3.6 * k) * Real.sqrt M := hZ
      _ ≤ Real.sqrt (3.6 * k) * (a * Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left hM' (Real.sqrt_nonneg (3.6 * k))
      _ = a * (Real.sqrt (3.6 * k) * Real.sqrt δ) := by ring
      _ ≤ a * (1.9 * Real.sqrt (k * δ)) :=
        mul_le_mul_of_nonneg_left hroot ha
      _ = 1.9 * a * Real.sqrt (k * δ) := by ring
  calc
    |D - 0.4 * k| = |(D - 2 * Z - 0.4 * k) + 2 * Z| := by
      congr 1
      ring
    _ ≤ |D - 2 * Z - 0.4 * k| + |2 * Z| := by
      have hx := abs_le.mp (le_refl |D - 2 * Z - 0.4 * k|)
      have hy := abs_le.mp (le_refl |2 * Z|)
      apply abs_le.mpr
      constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
    _ = |D - 2 * Z - 0.4 * k| + 2 * |Z| := by
      rw [abs_mul]
      norm_num
    _ ≤ 0.9 * a ^ 2 * δ + 3.8 * a * Real.sqrt (k * δ) := by
      nlinarith only [hD, hMb, hZb]

end CubeSections.Inverse
