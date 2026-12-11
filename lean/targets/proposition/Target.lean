import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ r : ℚ,
    (∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Subgroup.center G = ⊥ ∧
        (Nat.card G : ℚ) /
          ((Finset.univ : Finset G).lcm
            (fun x : G => Nat.card (conjugatesOf x)) : ℚ) = r) ↔
      ∃ n : ℕ, 0 < n ∧ r = (n : ℚ)
