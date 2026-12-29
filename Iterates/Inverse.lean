module

public import Iterates.Branch
public import Mathlib.Analysis.Real.Sqrt

/-!
# A radical limit for the inverse branch
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

/-- The smaller of the two real preimages. -/
def pre (u : ℝ) : ℝ := (1 - Real.sqrt (1 - 4*u/3)) / 2

def radical (u : ℝ) (k : ℕ) : ℝ := 3^k * pre^[k] u

/-- A single function of the starting point, independent of the target time. -/
def H (u : ℝ) : ℝ := limUnder atTop (radical u)

private theorem unstep {t : ℝ} (ht : t < 1/2) : pre (step t) = t := by
  unfold pre step
  rw [show 1 - 4*(3*t*(1-t))/3 = (1-2*t)^2 by ring, Real.sqrt_sq (by linarith)]
  ring

private theorem shifted {t : ℝ} (ht : t ≤ 1) (k : ℕ) :
    pre^[k] (F t) = F (t / 3^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hk : t / 3^(k+1) ≤ 1/3 := by
      rw [pow_succ, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (3:ℝ)^k)).mpr
        (by rw [one_mul]; exact ht.trans (one_le_pow₀ (by norm_num)))) (by norm_num)
    have he := triple (t / 3^(k+1))
    rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at he
    rw [he, pow_succ, div_mul_eq_div_div]
    rw [pow_succ, div_mul_eq_div_div] at hk
    exact unstep (small_lt hk)

theorem radical_eq {t : ℝ} (ht : t ≤ 1) (k : ℕ) :
    radical (F t) k = t * series (-(t / 3^k)) := by
  unfold radical
  rw [shifted ht]
  unfold F
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem radical_limit {t : ℝ} (ht : t ≤ 1) :
    Tendsto (radical (F t)) atTop (𝓝 t) := by
  have he := funext (radical_eq ht)
  rw [he]
  exact tendsto_local t

theorem left_inv {t : ℝ} (ht : t ≤ 1) : H (F t) = t :=
  (radical_limit ht).limUnder_eq

theorem inverse {u : ℝ} (hu : u ≤ 1/2) :
    H u ≤ 1 ∧ F (H u) = u ∧ Tendsto (radical u) atTop (𝓝 (H u)) := by
  let a := min u 0
  have ha : a ≤ 0 := min_le_right _ _
  have hle : a ≤ 1 := ha.trans zero_le_one
  have hm : u ∈ Set.Icc (F a) (F 1) :=
    ⟨(F_le_self ha).trans (min_le_left _ _), hu.trans half_lt_F_one.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hle continuous_F.continuousOn hm
  rw [← he, left_inv ht.2]
  exact ⟨ht.2, rfl, radical_limit ht.2⟩

theorem H_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) : 0 ≤ H u := by
  by_contra! h
  linarith [F_le_self h.le, (inverse hu').2.1]

/-- On the interval needed for starting values in [0,1], k radicals
    approximate the inverse to within 1/(2 · 3^k - 1). -/
theorem inverse_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (k : ℕ) :
    |radical u k - H u| ≤ 1 / (2 * 3^k - 1) := by
  obtain ⟨ht, he, _⟩ := inverse hu'
  let t := H u
  have hp : 0 ≤ t := H_nonneg hu hu'
  have hpk : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have hpk' : (0:ℝ) < 3^k := by positivity
  let r : ℝ := 1/(2*3^k)
  have hr : r < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(3:ℝ)^k)).mpr
    linarith
  have hx : |-(t/3^k)|/2 ≤ r := by
    rw [abs_neg, abs_of_nonneg (div_nonneg hp hpk'.le), div_div, mul_comm]
    exact div_le_div_of_nonneg_right ht (by positivity)
  have h := geometric_error hx hr 1
  rw [sum_range_one, coeff_zero, pow_zero, one_mul, pow_one] at h
  change |radical u k - t| ≤ _
  have hk : radical u k = t * series (-(t/3^k)) := by
    rw [← (show F t = u from he)]
    exact radical_eq ht k
  rw [hk]
  calc
    _ = t * |series (-(t / 3^k)) - 1| := by
      rw [show t * series (-(t / 3^k)) - t = t * (series (-(t / 3^k)) - 1) by ring,
        abs_mul, abs_of_nonneg hp]
    _ ≤ 1 * (r * (1-r)⁻¹) := mul_le_mul ht h (abs_nonneg _) zero_le_one
    _ = 1 / (2 * 3^k - 1) := by
      have hn : 2 * (3:ℝ)^k - 1 ≠ 0 := by linarith
      unfold r
      field_simp

end Logistic
