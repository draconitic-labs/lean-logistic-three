module

public import Iterates.Paths

/-!
# The finite formula, over any field with distinct multiplier powers
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset

variable {K : Type*} [Field K]

/-- A horizontal step at exponent k weighs a^k. -/
def node (a : K) (k : ℕ) := a ^ k

/-- Increasing the exponent by d > 0 has this signed weight. -/
def weight (a : K) (k d : ℕ) := a^k * (-1)^d * (k.choose d : K)

theorem binomial_row (a x : K) (k : ℕ) :
    (a*x*(1-x))^k =
      node a k * x^k + ∑ i ∈ range k, weight a k (i+1) * x^(k+(i+1)) := by
  rw [show 1-x = (-1)*x+1 by ring, mul_pow, mul_pow, add_pow, sum_range_succ',
    mul_add, mul_sum, add_comm]
  congr 1
  · simp [node]
  apply sum_congr rfl
  intro i _
  rw [mul_pow, weight, pow_add, one_pow]
  ring

/-- Each power of every iterate has a sum over strict paths. Path lengths
    and the node powers are the only places where the time n occurs. -/
theorem expansion_eq {a : K} (ha : Function.Injective (node a)) (x : K) (n k : ℕ) :
    expansion (weight a) (fun l => x^l) (node a) n k =
      (((fun z => a*z*(1-z))^[n]) x)^k := by
  induction n generalizing k with
  | zero => exact expansion_initial _ _ _ _
  | succ n ih =>
    rw [expansion_next _ _ ha, Function.iterate_succ_apply']
    simp_rw [ih]
    exact (binomial_row a _ k).symm

/-- A finite sum of products, including time zero. -/
theorem finite_formula (x : ℝ) (n : ℕ) :
    step^[n] x =
      ∑ r ∈ range (n+1), paths (weight 3) (fun l => x^l) r 1 (dd (node 3) n) := by
  have h : Function.Injective (node (3 : ℝ)) :=
    (pow_right_strictMono₀ (show (1 : ℝ) < 3 by norm_num)).injective
  have he := (expansion_eq h x n 1).symm
  rw [pow_one] at he
  exact he

end Logistic
