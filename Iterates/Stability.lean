module

public import Iterates.Main

/-!
# The Poincaré function is nonexpanding on the positive half-line
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

theorem F_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F t ∧ F t ≤ 1 := by
  have hu (x : ℝ) : F x ≤ 1 := by
    have he := triple (x/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), step] at he
    nlinarith [sq_nonneg (F (x/3) - 1/2)]
  refine ⟨?_, hu t⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t (show (1:ℝ) < 3 by norm_num)
  induction k generalizing t with
  | zero =>
    rw [pow_zero] at hk
    simpa only [F_zero] using strict.monotoneOn (show 0 ∈ Set.Iic (1:ℝ) from zero_le_one)
      (show t ∈ Set.Iic (1:ℝ) from hk.le) ht
  | succ k ih =>
    rw [pow_succ] at hk
    have h := ih (t := t/3) (by positivity) ((div_lt_iff₀ (by norm_num)).mpr hk)
    have he := triple (t/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), step] at he
    rw [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hu _))

theorem nonexpanding {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |F x - F y| ≤ |x-y| := by
  have e (z : ℝ) (k : ℕ) : F (z / 3^k) = step (F (z / 3^(k+1))) := by
    rw [← triple, pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have h (k : ℕ) : |F x - F y| ≤ 3^k * |F (x/3^k) - F (y/3^k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [e x k, e y k] at ih
      apply ih.trans
      rw [pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let s := F (x/3^(k+1))
      let t := F (y/3^(k+1))
      have hs : 0 ≤ s ∧ s ≤ 1 := F_range (by positivity)
      have ht : 0 ≤ t ∧ t ≤ 1 := F_range (by positivity)
      have he : step s - step t = 3*(s-t)*(1-s-t) := by unfold step; ring
      change |step s - step t| ≤ 3 * |s - t|
      rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith [hs.2, ht.2],
        by linarith [hs.1, ht.1]⟩)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((tendsto_local x).sub (tendsto_local y)).abs
  intro k
  apply (h k).trans
  conv_lhs => lhs; rw [← abs_of_pos (show (0:ℝ) < 3^k by positivity)]
  rw [← abs_mul, mul_sub, F, F,
    ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]

theorem radical_range {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (k : ℕ) :
    0 ≤ radical u k ∧ radical u k ≤ 1 := by
  obtain ⟨ht, he, _⟩ := inverse hu'
  have hp := H_nonneg hu hu'
  have hk : 0 ≤ H u / 3^k := by positivity
  have h : radical u k = 3^k * F (H u / 3^k) := by
    calc
      _ = radical (F (H u)) k := by rw [he]
      _ = _ := by rw [radical_eq ht, F, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hf := (F_range hk).1
  have hw := nonexpanding hk (le_refl 0)
  rw [F_zero, sub_zero, sub_zero, abs_of_nonneg hf, abs_of_nonneg hk] at hw
  rw [h]
  refine ⟨by positivity, ?_⟩
  apply (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 3^k)).trans
  rwa [mul_div_cancel₀ _ (by positivity)]

end Logistic
