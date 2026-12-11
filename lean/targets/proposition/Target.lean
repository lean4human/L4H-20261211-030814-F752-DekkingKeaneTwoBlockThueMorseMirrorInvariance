import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x : ℕ → Bool,
    x 0 = false →
    x 1 = false →
    (∀ n : ℕ,
      x (3 * n) = x (2 * n) ∧
      x (3 * n + 1) = x (2 * n + 1) ∧
      x (3 * n + 2) = !(x (2 * n + 1))) →
    ∀ (m : ℕ) (w : Fin m → Bool),
      (∃ i : ℕ, ∀ k : Fin m, x (i + k.val) = w k) →
      ∃ j : ℕ, ∀ k : Fin m, x (j + k.val) = !(w k)
