-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology

namespace CubeSections.LogBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def squareLower (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => squareLower a n * squareLower a n / 1000000000

private def squareUpper (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 =>
      (squareUpper a n * squareUpper a n + 999999999) / 1000000000

private lemma round_down_sq (a : ℕ) :
    ((a * a / 1000000000 : ℕ) : ℝ) / 1000000000 ≤
      ((a : ℝ) / 1000000000) ^ 2 := by
  have h : (a * a / 1000000000) * 1000000000 ≤ a * a :=
    Nat.div_mul_le_self _ _
  have h' :
      ((a * a / 1000000000 : ℕ) : ℝ) * 1000000000 ≤
        (a : ℝ) * (a : ℝ) := by
    exact_mod_cast h
  nlinarith

private lemma round_up_sq (a : ℕ) :
    ((a : ℝ) / 1000000000) ^ 2 ≤
      (((a * a + 999999999) / 1000000000 : ℕ) : ℝ) / 1000000000 := by
  have h :
      a * a ≤ ((a * a + 999999999) / 1000000000) * 1000000000 := by
    omega
  have h' :
      (a : ℝ) * (a : ℝ) ≤
        (((a * a + 999999999) / 1000000000 : ℕ) : ℝ) * 1000000000 := by
    exact_mod_cast h
  nlinarith

private lemma exp_lower_squares (a n : ℕ) (t : ℝ)
    (h : (a : ℝ) / 1000000000 ≤ Real.exp t) :
    ((squareLower a n : ℕ) : ℝ) / 1000000000 ≤
      Real.exp ((2 : ℝ) ^ n * t) := by
  induction n with
  | zero =>
      simpa [squareLower] using h
  | succ n ih =>
      calc
        ((squareLower a (n + 1) : ℕ) : ℝ) / 1000000000
            ≤ (((squareLower a n : ℕ) : ℝ) / 1000000000) ^ 2 :=
          round_down_sq _
        _ ≤ (Real.exp ((2 : ℝ) ^ n * t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
        _ = Real.exp ((2 : ℝ) ^ (n + 1) * t) := by
          rw [pow_two, ← Real.exp_add, pow_succ]
          congr 1
          ring

private lemma exp_upper_squares (a n : ℕ) (t : ℝ)
    (h : Real.exp t ≤ (a : ℝ) / 1000000000) :
    Real.exp ((2 : ℝ) ^ n * t) ≤
      ((squareUpper a n : ℕ) : ℝ) / 1000000000 := by
  induction n with
  | zero =>
      simpa [squareUpper] using h
  | succ n ih =>
      calc
        Real.exp ((2 : ℝ) ^ (n + 1) * t)
            = (Real.exp ((2 : ℝ) ^ n * t)) ^ 2 := by
              rw [pow_two, ← Real.exp_add, pow_succ]
              congr 1
              ring
        _ ≤ (((squareUpper a n : ℕ) : ℝ) / 1000000000) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le ih 2
        _ ≤ ((squareUpper a (n + 1) : ℕ) : ℝ) / 1000000000 :=
          round_up_sq _

theorem leading : (0.6465 : ℝ) < Real.log (6 / Real.pi) := by
  have hbase :
      Real.exp ((0.6465 : ℝ) / 4096) ≤
        (1000157862 : ℝ) / 1000000000 := by
    have h := Real.add_one_le_exp (-((0.6465 : ℝ) / 4096))
    have hm := mul_le_mul_of_nonneg_left h
      (Real.exp_pos ((0.6465 : ℝ) / 4096)).le
    have heq :
        Real.exp ((0.6465 : ℝ) / 4096) *
          Real.exp (-((0.6465 : ℝ) / 4096)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq] at hm
    nlinarith
  have hbound :=
    exp_upper_squares 1000157862 12 ((0.6465 : ℝ) / 4096) hbase
  have hexp : Real.exp (0.6465 : ℝ) < (21 : ℝ) / 11 := by
    calc
      Real.exp (0.6465 : ℝ)
          ≤ ((squareUpper 1000157862 12 : ℕ) : ℝ) / 1000000000 := by
            convert hbound using 1; norm_num
      _ < (21 : ℝ) / 11 := by
        norm_num [squareUpper]
  have hpi : Real.pi < (22 : ℝ) / 7 := by
    have h := Real.pi_lt_d4
    linarith
  have hratio : (21 : ℝ) / 11 < 6 / Real.pi := by
    apply (lt_div_iff₀ Real.pi_pos).2
    nlinarith
  have hlog :=
    Real.log_lt_log (Real.exp_pos (0.6465 : ℝ)) (lt_trans hexp hratio)
  simpa only [Real.log_exp] using hlog

theorem heat_log : Real.log (1 + 2 / (3 * 0.006)) < 4.72 := by
  have hbase :
      (1000144042 : ℝ) / 1000000000 ≤
        Real.exp ((4.72 : ℝ) / 32768) := by
    have h := Real.add_one_le_exp ((4.72 : ℝ) / 32768)
    linarith
  have hbound :=
    exp_lower_squares 1000144042 15 ((4.72 : ℝ) / 32768) hbase
  have hexp :
      (1 + 2 / (3 * 0.006) : ℝ) < Real.exp (4.72 : ℝ) := by
    calc
      (1 + 2 / (3 * 0.006) : ℝ)
          < ((squareLower 1000144042 15 : ℕ) : ℝ) / 1000000000 := by
            norm_num [squareLower]
      _ ≤ Real.exp (4.72 : ℝ) := by
        convert hbound using 1; norm_num
  have hlog := Real.log_lt_log
    (by norm_num : (0 : ℝ) < 1 + 2 / (3 * 0.006)) hexp
  simpa only [Real.log_exp] using hlog

theorem energy_log : Real.log (1.86) < 0.621 := by
  have hbase :
      (1000606445 : ℝ) / 1000000000 ≤
        Real.exp ((0.621 : ℝ) / 1024) := by
    have h := Real.add_one_le_exp ((0.621 : ℝ) / 1024)
    linarith
  have hbound :=
    exp_lower_squares 1000606445 10 ((0.621 : ℝ) / 1024) hbase
  have hexp : (1.86 : ℝ) < Real.exp (0.621 : ℝ) := by
    calc
      (1.86 : ℝ)
          < ((squareLower 1000606445 10 : ℕ) : ℝ) / 1000000000 := by
            norm_num [squareLower]
      _ ≤ Real.exp (0.621 : ℝ) := by
        convert hbound using 1; norm_num
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 1.86) hexp
  simpa only [Real.log_exp] using hlog

end CubeSections.LogBounds
