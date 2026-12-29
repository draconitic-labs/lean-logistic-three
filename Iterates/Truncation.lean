module

public import Iterates.Stability

/-!
# An explicit error bound for the complete computation
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

private theorem series_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ series x :=
  (summable x).hasSum.nonneg (fun i => mul_nonneg (coeff_bounds i).1 (pow_nonneg hx i))

/-- Control at a positive point three times as large as the argument of interest. -/
theorem growth (m : ℕ) :
    3 * (1 + 3^m * series (3^m)) ≤ 9 ^ (2^m) := by
  induction m with
  | zero =>
    have h := geometric_error (x := 1) (r := 1/2) (by norm_num) (by norm_num) 0
    norm_num at h ⊢
    linarith [le_abs_self (series 1)]
  | succ m ih =>
    have hp : 0 ≤ 3^m * series (3^m) :=
      mul_nonneg (by positivity) (series_nonneg (by positivity))
    calc
      _ ≤ (3 * (1 + 3^m * series (3^m)))^2 := by
        rw [pow_succ' (3:ℝ), series_triple]
        nlinarith
      _ ≤ _ := by
        rw [pow_succ 2, pow_mul]
        exact pow_le_pow_left₀ (by linarith) ih 2

theorem tail {x M : ℝ} (hx : |x| ≤ (1/3)*M) (N : ℕ) :
    |series x - ∑ i ∈ range N, coeff i * x^i| ≤ (1/3)^N * series M := by
  have hp : 0 ≤ M := by linarith [abs_nonneg x]
  have h := ((hasSum_nat_add_iff' N).mpr (summable M).hasSum).mul_left ((1/3:ℝ)^N)
  have he : 0 ≤ ∑ i ∈ range N, coeff i * M^i :=
    sum_nonneg (fun i _ => mul_nonneg (coeff_bounds i).1 (pow_nonneg hp i))
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_self (series M) he)
    (by positivity : (0:ℝ) ≤ (1/3)^N))
  rw [← Real.norm_eq_abs]
  apply ((hasSum_nat_add_iff' N).mpr (summable x).hasSum).norm_le_of_bounded h
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff_bounds _).1, abs_pow]
  calc
    _ ≤ coeff (i+N) * ((1/3)*M)^(i+N) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (coeff_bounds _).1
    _ = (1/3)^(i+N) * (coeff (i+N) * M^(i+N)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (mul_nonneg (coeff_bounds _).1 (by positivity))

def truncF (N : ℕ) (t : ℝ) : ℝ := t * ∑ i ∈ range N, coeff i * (-t)^i

theorem trunc_error (n N : ℕ) {t : ℝ} (ht : |t| ≤ 3^n) :
    |F t - truncF N t| ≤ (1/3)^N * 9^(2^(n+1)) := by
  have hm : |t| ≤ 3^(n+1) := ht.trans (by rw [pow_succ]; linarith [abs_nonneg t])
  have he : |(-t)| ≤ 1/3 * 3^(n+1) := by rw [abs_neg, pow_succ]; linarith
  have hs : 0 ≤ series (3^(n+1)) := series_nonneg (by positivity)
  have hi := mul_le_mul_of_nonneg_right hm hs
  have hl : |t| * series (3^(n+1)) ≤ 9^(2^(n+1)) := by
    linarith [growth (n+1), mul_nonneg (abs_nonneg t) hs]
  unfold F truncF
  rw [← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_left (tail he N) (abs_nonneg t)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- Use k nested square roots and N terms of a single series. -/
def approx (x : ℝ) (n k N : ℕ) : ℝ :=
  truncF N (3^n * radical (fold x) k)

theorem approx_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {n : ℕ} (hn : 0 < n) (k N : ℕ) :
    |step^[n] x - approx x n k N| ≤
      3^n * (1 / (2 * 3^k - 1)) + (1/3)^N * 9^(2^(n+1)) := by
  have hu : 0 ≤ fold x := le_min hx (sub_nonneg.mpr hx')
  have hp := H_nonneg hu (fold_le x)
  obtain ⟨hs, hs'⟩ := radical_range hu (fold_le x) k
  have h : |3^n * radical (fold x) k| ≤ 3^n := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hs'
  rw [formula_pos x hn, approx]
  refine (abs_sub_le _ (F (3^n * radical (fold x) k)) _).trans
    (add_le_add ?_ (trunc_error n N h))
  apply (nonexpanding (by positivity) (by positivity)).trans
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ)<3^n), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (inverse_error hu (fold_le x) k) (by positivity)

/-- An explicit choice of the two cutoffs for absolute error at most 2/3^m. -/
theorem precision {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    |step^[n] x - approx x n (n+m) (2^(n+2)+m)| ≤ 2 / 3^m := by
  apply (approx_error hx hx' hn _ _).trans
  have h : (1:ℝ) ≤ 3^(n+m) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 3^n * (1 / 3^(n+m)) + (1/3)^((2:ℕ)^(n+2)+m) * 9^(2^(n+1)) := by
      gcongr
      linarith
    _ = (2:ℝ) / 3^m := by
      have he : (9:ℝ) ^ (2^(n+1)) = 3 ^ (2^(n+2)) := by
        rw [pow_succ 2 (n+1), mul_comm, pow_mul]
        norm_num
      rw [he, pow_add (3:ℝ) n m, pow_add (1/3:ℝ), div_pow, div_pow, one_pow, one_pow]
      field_simp
      ring

end Logistic
