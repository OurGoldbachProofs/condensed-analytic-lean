import Mathlib

theorem Conjectures.Goldbach.GasR1limMittagLeffler :
    ∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n),
      (∀ n, Function.Surjective (f n)) →
      Function.Surjective (fun (a : ∀ n, A n) (n : ℕ) => a n - f n (a (n + 1))) := by
  intro A _ f hf b
  choose g hg using fun n (x : A n) => hf n (x - b n)
  let a : (n : ℕ) → A n := fun n => Nat.rec (motive := A) 0 (fun k x => g k x) n
  refine ⟨a, ?_⟩
  funext n
  change a n - f n (a (n + 1)) = b n
  have hstep : a (n + 1) = g n (a n) := rfl
  rw [hstep, hg]
  abel
