module

public import Iterates.Main
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An alternative inverse with no nested iteration
-/

@[expose] public section
noncomputable section
namespace Logistic

open MeasureTheory Set

/-- Length of a sublevel set, measured from a known lower endpoint. -/
def byLength (u : ℝ) : ℝ :=
  min u 0 + volume.real {t | t ∈ Icc (min u 0) 1 ∧ F t ≤ u}

theorem length_eq {u : ℝ} (hu : u ≤ 1/2) : byLength u = H u := by
  obtain ⟨ht, he, _⟩ := inverse hu
  have ha : min u 0 ≤ 0 := min_le_right _ _
  have hb : min u 0 ≤ H u :=
    (strict.le_iff_le (show min u 0 ∈ Iic (1:ℝ) from ha.trans zero_le_one) ht).mp
      (by rw [he]; exact (F_le_self ha).trans (min_le_left _ _))
  have hs : {t | t ∈ Icc (min u 0) 1 ∧ F t ≤ u} = Icc (min u 0) (H u) := by
    ext t
    constructor
    · rintro ⟨⟨ha', ht'⟩, h⟩
      exact ⟨ha', (strict.le_iff_le ht' ht).mp (by rwa [he])⟩
    · rintro ⟨ha', ht'⟩
      have hk := ht'.trans ht
      exact ⟨⟨ha', hk⟩, (strict.monotoneOn hk ht ht').trans_eq he⟩
  rw [byLength, hs, Real.volume_real_Icc_of_le hb]
  ring

theorem formula_length (x : ℝ) {n : ℕ} (hn : 0 < n) :
    step^[n] x = F (3^n * byLength (fold x)) := by
  rw [length_eq (fold_le x), formula_pos x hn]

end Logistic
