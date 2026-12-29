module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A globally convergent power series for the multiplier three
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

/-- Positive coefficients. The first index is zero. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 =>
    (∑ i : Fin (n+1), coeff i.val * coeff (n - i.val)) / (3^(n+1) - 1)
termination_by k => k
decreasing_by all_goals omega

@[simp] theorem coeff_zero : coeff 0 = 1 := by rw [coeff]

private theorem linear_growth (n : ℕ) : 2 * (n + 1 : ℝ) ≤ 3^(n+1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem coeff_succ (n : ℕ) :
    (3^(n+1) - 1) * coeff (n+1) = ∑ i ∈ range (n+1), coeff i * coeff (n-i) := by
  have h : 0 < (3:ℝ)^(n+1)-1 := lt_of_lt_of_le (by positivity) (linear_growth n)
  rw [coeff, mul_div_cancel₀ _ h.ne']
  exact Fin.sum_univ_eq_sum_range (fun i => coeff i * coeff (n-i)) _

theorem coeff_bounds (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ (1/2 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      have h : 0 < (3:ℝ)^(n+1)-1 := lt_of_lt_of_le (by positivity) (linear_growth n)
      constructor
      · apply nonneg_of_mul_nonneg_right _ h
        rw [coeff_succ]
        apply sum_nonneg
        intro i hi
        exact mul_nonneg (ih i (mem_range.mp hi)).1 (ih (n-i) (by omega)).1
      apply le_of_mul_le_mul_left _ h
      rw [coeff_succ]
      calc
        _ ≤ ∑ _i ∈ range (n+1), (1/2 : ℝ)^n := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          have hi'' : i + (n-i) = n := by omega
          have h₁ := ih i hi'
          have h₂ := ih (n-i) (by omega)
          exact (mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)).trans
            (le_of_eq (by rw [← pow_add, hi'']))
        _ = 2 * (n + 1 : ℝ) * (1/2 : ℝ)^(n+1) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (linear_growth n) (by positivity)

def series (x : ℝ) : ℝ := ∑' n : ℕ, coeff n * x^n

private theorem scale {x : ℝ} (h : Summable fun n : ℕ => coeff n * x^n) :
    HasSum (fun n : ℕ => coeff n * (3*x)^n) (series x + x * (series x * series x)) := by
  have g := (hasSum_sum_range_mul_of_summable_norm h.norm h.norm).mul_left x
  have f := (hasSum_nat_add_iff' 1).mpr h.hasSum
  apply (hasSum_nat_add_iff' 1).mp
  have he (n : ℕ) : coeff (n+1) * (3*x)^(n+1) =
      coeff (n+1) * x^(n+1) +
        x * ∑ i ∈ range (n+1), coeff i * x^i * (coeff (n-i) * x^(n-i)) := by
    have hs : (∑ i ∈ range (n+1), coeff i * x^i * (coeff (n-i) * x^(n-i))) =
        ((3:ℝ)^(n+1)-1) * coeff (n+1) * x^n := by
      rw [coeff_succ, Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [mul_mul_mul_comm, ← pow_add, show i+(n-i) = n by omega]
    rw [hs, mul_pow, pow_succ x]
    ring
  simp_rw [he]
  convert f.add g using 1
  simp only [series, sum_range_one, coeff_zero, pow_zero]
  ring

theorem norm_bound (x : ℝ) (n : ℕ) :
    ‖coeff n * x^n‖ ≤ (|x|/2)^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff_bounds n).1, abs_pow]
  have h := mul_le_mul_of_nonneg_right (coeff_bounds n).2 (pow_nonneg (abs_nonneg x) n)
  rwa [← mul_pow, show 1/2 * |x| = |x|/2 by ring] at h

/-- Absolute convergence, bootstrapping the geometric bound with the functional equation. -/
theorem summable (x : ℝ) : Summable (fun n : ℕ => coeff n * x^n) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |x| (show (1:ℝ) < 3 by norm_num)
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hk
    exact Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity)
      (by linarith : |x| / 2 < 1)) (norm_bound x)
  | succ k ih =>
    rw [pow_succ] at hk
    have h : |x/3| < (3:ℝ)^k := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact (div_lt_iff₀ (by norm_num : (0:ℝ)<3)).mpr hk
    simpa only [mul_div_cancel₀ x (by norm_num : (3:ℝ) ≠ 0)] using (scale (ih (x/3) h)).summable

theorem series_triple (x : ℝ) :
    series (3*x) = series x + x * (series x * series x) :=
  (scale (summable x)).tsum_eq

theorem continuous_series : Continuous series := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : ContinuousOn series (Metric.ball (0:ℝ) (|x|+1)) := by
    apply continuousOn_tsum (f := fun n : ℕ => fun y : ℝ => coeff n * y^n)
      (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
      (summable (|x|+1))
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff_bounds n).1, abs_pow]
    apply mul_le_mul_of_nonneg_left _ (coeff_bounds n).1
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact hy.le
  apply hc.continuousAt
  exact Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball])

end Logistic
