module

public import Iterates.Series
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The real inverse branch and a finite error bound
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

def step (x : ℝ) : ℝ := 3 * x * (1-x)

/-- The Poincaré function with derivative one at zero. -/
def F (x : ℝ) : ℝ := x * series (-x)

theorem continuous_F : Continuous F :=
  continuous_id.mul (continuous_series.comp continuous_id.neg)

theorem triple (x : ℝ) : F (3*x) = step (F x) := by
  unfold F step
  rw [← mul_neg, series_triple]
  ring

/-- The remainder of the normalized series after N terms. -/
theorem geometric_error {x r : ℝ} (hx : |x| / 2 ≤ r) (hr : r < 1) (N : ℕ) :
    |series x - ∑ i ∈ range N, coeff i * x^i| ≤ r^N * (1-r)⁻¹ := by
  have hm := (hasSum_geometric_of_lt_one
    (le_trans (by positivity : 0 ≤ |x| / 2) hx) hr).mul_left (r^N)
  rw [← Real.norm_eq_abs]
  apply ((hasSum_nat_add_iff' N).mpr (summable x).hasSum).norm_le_of_bounded hm
  intro i
  apply (norm_bound x (i+N)).trans
  rw [← pow_add, add_comm N i]
  exact pow_le_pow_left₀ (by positivity) hx _

@[simp] theorem series_zero : series 0 = 1 := by
  have h := geometric_error (x := 0) (r := 0) (by norm_num) (by norm_num) 1
  simpa only [sum_range_one, coeff_zero, pow_zero, one_mul, pow_one, zero_mul,
    abs_nonpos_iff, sub_eq_zero] using h

@[simp] theorem F_zero : F 0 = 0 := by simp [F]

theorem F_le_self {x : ℝ} (hx : x ≤ 0) : F x ≤ x := by
  have h : 1 ≤ series (-x) := by
    simpa [series] using (summable (-x)).le_tsum 0
      (fun j _ => mul_nonneg (coeff_bounds j).1 (pow_nonneg (neg_nonneg.mpr hx) j))
  exact (mul_le_mul_of_nonpos_left h hx).trans_eq (mul_one _)

private theorem small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    4/5 * x ≤ F x ∧ F x ≤ 6/5 * x := by
  have h := geometric_error (x := -x) (r := 1/6)
    (by rw [abs_neg, abs_of_nonneg hx]; linarith) (by norm_num) 1
  rw [sum_range_one, coeff_zero, pow_zero, one_mul, abs_le] at h
  unfold F
  rw [mul_comm x (series (-x))]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [h.1]) hx,
    mul_le_mul_of_nonneg_right (by linarith [h.2]) hx⟩

theorem small_lt {x : ℝ} (hx : x ≤ 1/3) : F x < 1/2 := by
  rcases le_total x 0 with h | h
  · linarith [F_le_self h]
  · linarith [(small h hx).2]

theorem half_lt_F_one : 1/2 < F 1 := by
  obtain ⟨h, h'⟩ := small (show (0:ℝ) ≤ 1/3 by norm_num) le_rfl
  have ht := triple (1/3)
  rw [show (3:ℝ)*(1/3) = 1 by norm_num, step] at ht
  nlinarith [mul_nonneg (show 0 ≤ F (1/3) - 4/15 by linarith)
    (show 0 ≤ 2/5 - F (1/3) by linarith)]

private theorem reflect {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : F x ≤ F y) : F (x/3) ≤ F (y/3) := by
  have e (z : ℝ) : F z = step (F (z/3)) := by
    simpa only [mul_div_cancel₀ z (by norm_num : (3:ℝ) ≠ 0)] using triple (z/3)
  rw [e x, e y, step, step] at h
  by_contra! h'
  have a := small_lt (show x/3 ≤ 1/3 by linarith)
  have b := small_lt (show y/3 ≤ 1/3 by linarith)
  nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1-F (x/3)-F (y/3) by linarith)]

theorem tendsto_local (x : ℝ) :
    Tendsto (fun k : ℕ => x * series (-(x / 3^k))) atTop (𝓝 x) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3⁻¹ by norm_num) (by norm_num)
  have ht : Tendsto (fun k : ℕ => -(x / 3^k)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, mul_zero, neg_zero] using (h.const_mul x).neg
  simpa only [Function.comp_apply, series_zero, mul_one] using
    (continuous_series.continuousAt.tendsto.comp ht).const_mul x

/-- At scale one third, F is below one half. There the quadratic is
    increasing, so any failure of strict monotonicity would persist at all
    smaller scales and contradict the linear term. -/
theorem strict : StrictMonoOn F (Set.Iic 1) := by
  intro x hx y hy hxy
  by_contra! h
  have bound (z : ℝ) (hz : z ≤ 1) (k : ℕ) : z / 3^k ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (3:ℝ)^k)).mpr
      (by rw [one_mul]; exact hz.trans (one_le_pow₀ (by norm_num)))
  have H (k : ℕ) : F (y/3^k) ≤ F (x/3^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ, div_mul_eq_div_div, div_mul_eq_div_div]
      exact reflect (bound _ hy _) (bound _ hx _) ih
  apply hxy.not_ge
  apply le_of_tendsto_of_tendsto' (tendsto_local y) (tendsto_local x)
  intro k
  have hi := H k
  simp only [F, div_mul_eq_mul_div] at hi
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (3:ℝ)^k)).mp hi

end Logistic
