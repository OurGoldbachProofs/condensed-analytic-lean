import Mathlib
open Lean Elab Command
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
private partial def checkIffScope (stx : Syntax) : CommandElabM Unit := do
  match stx with
  | `($lhs ↔ $_rhs) =>
    match lhs with
    | `($_premise → $_result) =>
      throwErrorAt lhs "Parenthesize the intended scope: H → (A ↔ B) or (H → A) ↔ B"
    | _ => pure ()
  | _ => pure ()
  for child in stx.getArgs do checkIffScope child
elab "#check_statement_scope " t:term : command => checkIffScope t

-- Task 1: L-goldbach-gas-tempered-cauchy-closure
#check_statement_scope (∀ f g : PowerSeries ℤ, (∃ N₁ k₁ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m f| ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁) → (∃ N₂ k₂ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂) → ∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m (f * g)| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k)
def wave1_stmt_1 : Prop := ∀ f g : PowerSeries ℤ, (∃ N₁ k₁ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m f| ≤ (N₁ : ℤ) * ((m : ℤ) + 1) ^ k₁) → (∃ N₂ k₂ : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N₂ : ℤ) * ((m : ℤ) + 1) ^ k₂) → ∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m (f * g)| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k

-- Task 2: L-goldbach-gas-cyclotomic-units
#check_statement_scope (∀ d : ℕ, 1 ≤ d → ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k) ∧ (1 - PowerSeries.X ^ d) * g = 1)
def wave1_stmt_2 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ m : ℕ, |PowerSeries.coeff m g| ≤ (N : ℤ) * ((m : ℤ) + 1) ^ k) ∧ (1 - PowerSeries.X ^ d) * g = 1

-- Task 3: L-goldbach-gas-archimedean-kernel
#check_statement_scope (∀ m : ℕ, 2 ≤ m → (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹)) ∧ (∀ x : ℝ, ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (1 - (m : PowerSeries ℤ) * PowerSeries.X) * g)))
def wave1_stmt_3 : Prop := ∀ m : ℕ, 2 ≤ m → (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹)) ∧ (∀ x : ℝ, ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * ((m : ℝ) ^ n)⁻¹) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (1 - (m : PowerSeries ℤ) * PowerSeries.X) * g))

-- Task 4: L-goldbach-gas-padic-kernel
#check_statement_scope (∀ (p : ℕ) [Fact p.Prime], (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n)) ∧ (∀ x : ℤ_[p], ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (PowerSeries.X - (p : PowerSeries ℤ)) * g)))
def wave1_stmt_4 : Prop := ∀ (p : ℕ) [Fact p.Prime], (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → Summable (fun n : ℕ => ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n)) ∧ (∀ x : ℤ_[p], ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = x) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ n) = 0 ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (PowerSeries.X - (p : PowerSeries ℤ)) * g))

-- Task 5: L-goldbach-gas-mod-p-fiber
#check_statement_scope (∀ (p : ℕ) [Fact p.Prime], (∀ h : PowerSeries (ZMod p), ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = 0) ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (p : PowerSeries ℤ) * g)))
def wave1_stmt_5 : Prop := ∀ (p : ℕ) [Fact p.Prime], (∀ h : PowerSeries (ZMod p), ∃ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ ∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = PowerSeries.coeff n h) ∧ (∀ f : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n f| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) → ((∀ n : ℕ, ((PowerSeries.coeff n f : ℤ) : ZMod p) = 0) ↔ ∃ g : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n g| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ f = (p : PowerSeries ℤ) * g))

-- Task 6: L-goldbach-gas-cross-place-comaximal
#check_statement_scope ((∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ ≠ p₂ → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p₁ : PowerSeries ℤ)) + v * (PowerSeries.X - (p₂ : PowerSeries ℤ)) = 1) ∧ (∀ p m : ℕ, p.Prime → 2 ≤ m → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1))
def wave1_stmt_6 : Prop := (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ ≠ p₂ → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p₁ : PowerSeries ℤ)) + v * (PowerSeries.X - (p₂ : PowerSeries ℤ)) = 1) ∧ (∀ p m : ℕ, p.Prime → 2 ≤ m → ∃ u v : PowerSeries ℤ, (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n u| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ (∃ N k : ℕ, ∀ n : ℕ, |PowerSeries.coeff n v| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ k) ∧ u * (PowerSeries.X - (p : PowerSeries ℤ)) + v * (1 - (m : PowerSeries ℤ) * PowerSeries.X) = 1)

-- Task 7: L-goldbach-gas-modular-tempered
#check_statement_scope ((∀ k : ℕ, ∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ => (ArithmeticFunction.sigma k m : ℤ)))| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d) ∧ (∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n ((PowerSeries.mk (fun m : ℕ => if m.Prime then (1 : ℤ) else 0)) ^ 2)| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d))
def wave1_stmt_7 : Prop := (∀ k : ℕ, ∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ => (ArithmeticFunction.sigma k m : ℤ)))| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d) ∧ (∃ N d : ℕ, ∀ n : ℕ, |PowerSeries.coeff n ((PowerSeries.mk (fun m : ℕ => if m.Prime then (1 : ℤ) else 0)) ^ 2)| ≤ (N : ℤ) * ((n : ℤ) + 1) ^ d)

-- Task 8: L-goldbach-gas-berkovich-norms
#check_statement_scope ((∀ t : ℝ, 0 < t → t ≤ 1 → (∀ a b : ℤ, (|(a * b : ℤ)| : ℝ) ^ t = (|a| : ℝ) ^ t * (|b| : ℝ) ^ t) ∧ (∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t)) ∧ (∀ (p : ℕ) [Fact p.Prime] (t : ℝ), 0 < t → (∀ a b : ℤ, (‖((a * b : ℤ) : ℚ_[p])‖ : ℝ) ^ t = (‖(a : ℚ_[p])‖ : ℝ) ^ t * (‖(b : ℚ_[p])‖ : ℝ) ^ t) ∧ (∀ a b : ℤ, (‖((a + b : ℤ) : ℚ_[p])‖ : ℝ) ^ t ≤ max ((‖(a : ℚ_[p])‖ : ℝ) ^ t) ((‖(b : ℚ_[p])‖ : ℝ) ^ t))))
def wave1_stmt_8 : Prop := (∀ t : ℝ, 0 < t → t ≤ 1 → (∀ a b : ℤ, (|(a * b : ℤ)| : ℝ) ^ t = (|a| : ℝ) ^ t * (|b| : ℝ) ^ t) ∧ (∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t)) ∧ (∀ (p : ℕ) [Fact p.Prime] (t : ℝ), 0 < t → (∀ a b : ℤ, (‖((a * b : ℤ) : ℚ_[p])‖ : ℝ) ^ t = (‖(a : ℚ_[p])‖ : ℝ) ^ t * (‖(b : ℚ_[p])‖ : ℝ) ^ t) ∧ (∀ a b : ℤ, (‖((a + b : ℤ) : ℚ_[p])‖ : ℝ) ^ t ≤ max ((‖(a : ℚ_[p])‖ : ℝ) ^ t) ((‖(b : ℚ_[p])‖ : ℝ) ^ t)))

-- Task 9: L-goldbach-gas-fixed-radius-ring
#check_statement_scope ((∀ r : ℝ, 0 < r → r < 1 → ∀ f g : LaurentSeries ℤ, (∃ r₁ : ℝ, r < r₁ ∧ Filter.Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * r₁ ^ n) Filter.atTop (nhds 0)) → (∃ r₂ : ℝ, r < r₂ ∧ Filter.Tendsto (fun n : ℕ => |(g.coeff (n : ℤ) : ℝ)| * r₂ ^ n) Filter.atTop (nhds 0)) → (∃ r₃ : ℝ, r < r₃ ∧ Filter.Tendsto (fun n : ℕ => |((f + g).coeff (n : ℤ) : ℝ)| * r₃ ^ n) Filter.atTop (nhds 0)) ∧ (∃ r₄ : ℝ, r < r₄ ∧ Filter.Tendsto (fun n : ℕ => |((f * g).coeff (n : ℤ) : ℝ)| * r₄ ^ n) Filter.atTop (nhds 0))) ∧ (∀ (r : ℝ) (n : ℕ) (c : ℕ → ℝ), 0 < r → r < 1 → r ^ n < 2 * (1 - r) → (∀ i : ℕ, |c i| ≤ (1 : ℝ) / 2) → (∑' k : ℕ, |c (n + k)| * r ^ (n + k)) < 1))
def wave1_stmt_9 : Prop := (∀ r : ℝ, 0 < r → r < 1 → ∀ f g : LaurentSeries ℤ, (∃ r₁ : ℝ, r < r₁ ∧ Filter.Tendsto (fun n : ℕ => |(f.coeff (n : ℤ) : ℝ)| * r₁ ^ n) Filter.atTop (nhds 0)) → (∃ r₂ : ℝ, r < r₂ ∧ Filter.Tendsto (fun n : ℕ => |(g.coeff (n : ℤ) : ℝ)| * r₂ ^ n) Filter.atTop (nhds 0)) → (∃ r₃ : ℝ, r < r₃ ∧ Filter.Tendsto (fun n : ℕ => |((f + g).coeff (n : ℤ) : ℝ)| * r₃ ^ n) Filter.atTop (nhds 0)) ∧ (∃ r₄ : ℝ, r < r₄ ∧ Filter.Tendsto (fun n : ℕ => |((f * g).coeff (n : ℤ) : ℝ)| * r₄ ^ n) Filter.atTop (nhds 0))) ∧ (∀ (r : ℝ) (n : ℕ) (c : ℕ → ℝ), 0 < r → r < 1 → r ^ n < 2 * (1 - r) → (∀ i : ℕ, |c i| ≤ (1 : ℝ) / 2) → (∑' k : ℕ, |c (n + k)| * r ^ (n + k)) < 1)

-- Task 10: L-goldbach-gas-habiro-cyclotomic-div
#check_statement_scope ((∀ m r n : ℕ, 1 ≤ m → r * m ≤ n → (Polynomial.cyclotomic m ℤ) ^ r ∣ ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) ∧ (∀ m n : ℕ, 1 ≤ m → m ≤ n → Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) (∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) = 0))
def wave1_stmt_10 : Prop := (∀ m r n : ℕ, 1 ≤ m → r * m ≤ n → (Polynomial.cyclotomic m ℤ) ^ r ∣ ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) ∧ (∀ m n : ℕ, 1 ≤ m → m ≤ n → Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) (∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k : Polynomial ℤ)) = 0)

-- Task 11: L-goldbach-gas-light-gaseous-abelian
#check_statement_scope (∀ (R : Type) [CommRing R] (P M N : LightCondMod R) [CategoryTheory.InternallyProjective P] (φ : P ⟶ P) (f : M ⟶ N), CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app M) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app N) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.kernel f)) ∧ CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.cokernel f)))
def wave1_stmt_11 : Prop := ∀ (R : Type) [CommRing R] (P M N : LightCondMod R) [CategoryTheory.InternallyProjective P] (φ : P ⟶ P) (f : M ⟶ N), CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app M) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app N) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.kernel f)) ∧ CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre φ).app (CategoryTheory.Limits.cokernel f))
