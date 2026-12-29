module

public import Iterates.Inverse

/-!
# Exact formula for every real initial condition
-/

@[expose] public section
noncomputable section
namespace Logistic

open Finset Filter Topology

/-- Fold both halves of the parabola onto a single branch. -/
def fold (x : ℝ) := min x (1-x)

theorem fold_le (x : ℝ) : fold x ≤ 1/2 := by
  unfold fold
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem step_fold (x : ℝ) : step (fold x) = step x := by
  unfold fold step
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    ring

theorem iterate_F (t : ℝ) (n : ℕ) : step^[n] (F t) = F (3^n * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc, triple]

theorem formula_pos (x : ℝ) {n : ℕ} (hn : 0 < n) :
    step^[n] x = F (3^n * H (fold x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← iterate_F, (inverse (fold_le x)).2.1, Function.iterate_succ_apply,
    Function.iterate_succ_apply, step_fold]

/-- No choice of inverse branches depends on n. The zero case handles even
    starting points outside the fundamental branch. -/
theorem formula (x : ℝ) (n : ℕ) :
    step^[n] x = if n = 0 then x else F (3^n * H (min x (1-x))) := by
  split
  · subst n
    rfl
  · exact formula_pos x (Nat.pos_of_ne_zero (by assumption))

end Logistic
