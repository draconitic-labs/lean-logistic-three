module

public import Iterates.Branch
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Divided differences of powers
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset

variable {K : Type*} [Field K] {v : ℕ → K}

/-- The divided difference of z ↦ z^n on the nodes indexed by s. -/
def dd (v : ℕ → K) (n : ℕ) (s : Finset ℕ) : K :=
  ∑ i ∈ s, v i ^ n / ∏ j ∈ s.erase i, (v i - v j)

@[simp] theorem dd_one (v : ℕ → K) (n k : ℕ) : dd v n {k} = v k ^ n := by
  simp [dd]

/-- Separate one node. The factor it contributes to the denominator cancels. -/
theorem dd_insert (hv : Function.Injective v) {s : Finset ℕ} {k : ℕ}
    (hk : k ∉ s) (n : ℕ) :
    dd v (n+1) (insert k s) = v k * dd v n (insert k s) + dd v n s := by
  unfold dd
  rw [sum_insert hk, sum_insert hk, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  · rw [pow_succ', mul_div_assoc]
  apply sum_congr rfl
  intro i hi
  have hki : k ≠ i := by rintro rfl; contradiction
  have hkn : k ∉ s.erase i := fun h => hk (mem_of_mem_erase h)
  have hd := sub_ne_zero.mpr (hv.ne hki.symm)
  rw [erase_insert_of_ne hki, prod_insert hkn, pow_succ', ← div_div]
  rw [← div_div, ← mul_div_assoc, ← add_div]
  congr 1
  field_simp
  ring

theorem dd_succ (hv : Function.Injective v) {s : Finset ℕ} {k : ℕ}
    (hk : k ∈ s) (n : ℕ) :
    dd v (n+1) s = v k * dd v n s + dd v n (s.erase k) := by
  simpa only [insert_erase hk] using dd_insert hv (notMem_erase k s) n

theorem dd_init (hv : Function.Injective v) (s : Finset ℕ) (hs : 0 < s.card) :
    dd v 0 s = if s.card = 1 then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    split
    next h =>
      obtain ⟨a, rfl⟩ := card_eq_one.mp h
      simp
    next h =>
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < s.card by omega)
      have e : dd v 0 (s.erase a) = dd v 0 (s.erase b) := by
        rw [ih _ (erase_ssubset ha) (by rw [card_erase_of_mem ha]; omega),
          ih _ (erase_ssubset hb) (by rw [card_erase_of_mem hb]; omega),
          card_erase_of_mem ha, card_erase_of_mem hb]
      have f := dd_succ hv ha 0
      rw [e, dd_succ hv hb 0] at f
      have g := add_right_cancel f
      exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr g))).resolve_left
        (sub_ne_zero.mpr (hv.ne hab.symm))

theorem dd_zero (hv : Function.Injective v) (n : ℕ) (s : Finset ℕ)
    (hs : n + 1 < s.card) : dd v n s = 0 := by
  induction n generalizing s with
  | zero => exact (dd_init hv s (by omega)).trans (ite_eq_right (by omega))
  | succ n ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
    rw [dd_succ hv ha, ih _ (by omega), ih _ (by rw [card_erase_of_mem ha]; omega),
      mul_zero, add_zero]

end Logistic
