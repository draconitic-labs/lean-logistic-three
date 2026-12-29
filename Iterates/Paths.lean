module

public import Iterates.Differences

/-!
# Strictly increasing exponent paths
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset

variable {K : Type*} [Field K]

/-- Sum over all increasing paths with r edges from k. A step from i
    increases it by d ∈ {1,...,i} and contributes w i d. The terminal
    vertex l contributes y l. The function f sees the set of all vertices. -/
def paths (w : ℕ → ℕ → K) (y : ℕ → K) :
    ℕ → ℕ → (Finset ℕ → K) → K
  | 0, k, f => f {k} * y k
  | r+1, k, f =>
    ∑ i ∈ range k, w k (i+1) * paths w y r (k+(i+1)) (fun s => f (insert k s))

variable {v : ℕ → K} (w : ℕ → ℕ → K) (y : ℕ → K)

private theorem insert_ok {k i r : ℕ} {s : Finset ℕ}
    (hl : ∀ j ∈ s, k+(i+1) ≤ j) (hc : s.card = r+1) :
    (∀ j ∈ insert k s, k ≤ j) ∧ (insert k s).card = r+1+1 := by
  have hn : k ∉ s := fun h => (by have := hl k h; omega)
  constructor
  · intro j hj
    rcases mem_insert.mp hj with h|h
    · exact h.ge
    · have := hl j h
      omega
  · rw [card_insert_of_notMem hn, hc]

theorem paths_linear (r k : ℕ) (a : K) (f g h : Finset ℕ → K)
    (he : ∀ s, (∀ j ∈ s, k ≤ j) → s.card = r+1 → f s = a * g s + h s) :
    paths w y r k f = a * paths w y r k g + paths w y r k h := by
  induction r generalizing k f g h with
  | zero =>
    simp only [paths, he {k} (by simp) (by simp)]
    ring
  | succ r ih =>
    rw [paths, paths, paths, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have e := ih (k+(i+1)) (fun s => f (insert k s)) (fun s => g (insert k s))
      (fun s => h (insert k s)) (fun s hl hc => he _ (insert_ok hl hc).1 (insert_ok hl hc).2)
    rw [e]
    ring

theorem paths_too_long (hv : Function.Injective v) (n r k : ℕ) (hr : n < r) :
    paths w y r k (dd v n) = 0 := by
  have he := paths_linear w y r k 1 (dd v n) (dd v n) (dd v n)
    (fun s _ hc => by rw [dd_zero hv n s (by omega), mul_zero, add_zero])
  rw [one_mul] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

/-- One time step either stays at the first vertex or traverses one edge. -/
theorem paths_next (hv : Function.Injective v) (n r k : ℕ) :
    paths w y (r+1) k (dd v (n+1)) =
      v k * paths w y (r+1) k (dd v n) +
        ∑ i ∈ range k, w k (i+1) * paths w y r (k+(i+1)) (dd v n) := by
  rw [paths, paths, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e := paths_linear w y r (k+(i+1)) (v k) (fun s => dd v (n+1) (insert k s))
    (fun s => dd v n (insert k s)) (dd v n)
    (fun s hl _ => dd_insert hv (by intro h; have := hl k h; omega) n)
  rw [e]
  ring

/-- A finite sum with n appearing only in the length cutoff and the node powers. -/
def expansion (v : ℕ → K) (n k : ℕ) : K :=
  ∑ r ∈ range (n+1), paths w y r k (dd v n)

theorem expansion_initial (v : ℕ → K) (k : ℕ) : expansion w y v 0 k = y k := by
  simp [expansion, paths]

theorem expansion_next (hv : Function.Injective v) (n k : ℕ) :
    expansion w y v (n+1) k = v k * expansion w y v n k +
      ∑ i ∈ range k, w k (i+1) * expansion w y v n (k+(i+1)) := by
  have hdiag :
      (∑ r ∈ range (n+1+1), paths w y r k (dd v n)) = expansion w y v n k := by
    rw [sum_range_succ, paths_too_long w y hv n (n+1) k (by omega), add_zero]
    rfl
  rw [← hdiag, sum_range_succ', mul_add, mul_sum, expansion, sum_range_succ']
  simp_rw [paths_next w y hv n]
  rw [sum_add_distrib]
  have he :
      (∑ r ∈ range (n+1), ∑ i ∈ range k,
          w k (i+1) * paths w y r (k+(i+1)) (dd v n)) =
        ∑ i ∈ range k, w k (i+1) * expansion w y v n (k+(i+1)) := by
    rw [sum_comm]
    simp_rw [expansion, mul_sum]
  rw [he]
  simp only [paths, dd_one, pow_succ]
  ring

end Logistic
