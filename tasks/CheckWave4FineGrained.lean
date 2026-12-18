import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- 1. L-goldbach-gas-twistor-conic-brauer-split
noncomputable def check_L_goldbach_gas_twistor_conic_brauer_split : Prop :=
  (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧ (∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 + y ^ 2 + z ^ 2 = 0) ∧ (∀ u v : ℂ, (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 + (Complex.I * (u ^ 2 + v ^ 2)) ^ 2 = 0)

-- 2. L-goldbach-gas-twistor-antipodal-no-fixed
noncomputable def check_L_goldbach_gas_twistor_antipodal_no_fixed : Prop :=
  let σ : ℂ × ℂ → ℂ × ℂ := fun p => (-(starRingEnd ℂ p.2), starRingEnd ℂ p.1); (∀ p : ℂ × ℂ, σ (σ p) = (-p.1, -p.2)) ∧ (∀ (c : ℂ) (p : ℂ × ℂ), σ (c * p.1, c * p.2) = (starRingEnd ℂ c * (σ p).1, starRingEnd ℂ c * (σ p).2)) ∧ (∀ p : ℂ × ℂ, p ≠ (0, 0) → ¬ ∃ l : ℂ, σ p = (l * p.1, l * p.2))

-- 3. L-goldbach-gas-twistor-endomorphism-quaternion
noncomputable def check_L_goldbach_gas_twistor_endomorphism_quaternion : Prop :=
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]; ∃ φ : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective φ ∧ (∀ q : Quaternion ℝ, φ q * J = J * (φ q).map (starRingEnd ℂ)) ∧ (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * J = J * M.map (starRingEnd ℂ) → ∃ q : Quaternion ℝ, φ q = M)

-- 4. L-goldbach-gas-twistor-slope-even-rank
noncomputable def check_L_goldbach_gas_twistor_slope_even_rank : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V), (∀ v : V, σ (σ v) = v) → ∃ W : Submodule ℝ V, (∀ v : V, v ∈ W ↔ σ v = v) ∧ Module.finrank ℝ W = Module.finrank ℂ V) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (σ : V →ₛₗ[starRingEnd ℂ] V), (∀ v : V, σ (σ v) = -v) → Even (Module.finrank ℂ V))

-- 5. L-goldbach-gas-formal-taylor-groupoid
noncomputable def check_L_goldbach_gas_formal_taylor_groupoid : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], let T (a : K) (P : Polynomial K) : Polynomial K := ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C (a ^ n / (Nat.factorial n : K)) * (Polynomial.derivative^[n] P); (∀ a : K, ∀ P Q : Polynomial K, T a (P * Q) = T a P * T a Q) ∧ (∀ a b : K, ∀ P : Polynomial K, T a (T b P) = T (a + b) P) ∧ (∀ a : K, ∀ P : Polynomial K, T a P = P.comp (Polynomial.X + Polynomial.C a))

-- 6. L-goldbach-gas-banach-dr-exp-ode
noncomputable def check_L_goldbach_gas_banach_dr_exp_ode : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (D : E →L[ℂ] E), (∀ z w : ℂ, NormedSpace.exp ((z + w) • D) = NormedSpace.exp (z • D) * NormedSpace.exp (w • D)) ∧ (∀ z : ℂ, HasDerivAt (fun t : ℂ => NormedSpace.exp (t • D)) (D * NormedSpace.exp (z • D)) z)

-- 7. L-goldbach-gas-padic-exp-radius-wall
noncomputable def check_L_goldbach_gas_padic_exp_radius_wall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]), Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℚ_[p])) ↔ ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))

-- 8. L-goldbach-gas-weyl-algebra-char0-vs-charp
noncomputable def check_L_goldbach_gas_weyl_algebra_char0_vs_charp : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A B : Module.End K V), A * B - B * A = 1 → Subsingleton V) ∧ (∀ (p : ℕ) [Fact p.Prime], ∃ A B : Matrix (Fin p) (Fin p) (ZMod p), A * B - B * A = 1)

-- 9. L-goldbach-gas-finite-rank-nuclear-trace
noncomputable def check_L_goldbach_gas_finite_rank_nuclear_trace : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (n : ℕ) (φ : Fin n → (E →ₗ[ℝ] ℝ)) (y : Fin n → E) (f : Module.End ℝ E), (∀ x : E, f x = ∑ i : Fin n, φ i x • y i) → LinearMap.trace ℝ E f = ∑ i : Fin n, φ i (y i)

-- 10. L-goldbach-gas-nuclear-trace-cyclic
noncomputable def check_L_goldbach_gas_nuclear_trace_cyclic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → E) (g : E →L[ℝ] E), Summable (fun n : ℕ => ‖φ n‖ * ‖y n‖) → Summable (fun n : ℕ => ‖φ n‖ * ‖g (y n)‖) ∧ Summable (fun n : ℕ => ‖(φ n).comp g‖ * ‖y n‖) ∧ (∑' n : ℕ, φ n (g (y n))) = ∑' n : ℕ, ((φ n).comp g) (y n) ∧ ∀ (f : E →L[ℝ] E), (∀ x : E, f x = ∑' n : ℕ, φ n x • y n) → (∀ x : E, (g.comp f) x = ∑' n : ℕ, φ n x • g (y n)) ∧ (∀ x : E, (f.comp g) x = ∑' n : ℕ, ((φ n).comp g) x • y n)

-- 11. L-goldbach-gas-matrix-det-exp-trace
noncomputable def check_L_goldbach_gas_matrix_det_exp_trace : Prop :=
  ∀ (n : ℕ) (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), LinearMap.det (NormedSpace.exp A).toLinearMap = Complex.exp (LinearMap.trace ℂ (Fin n → ℂ) A.toLinearMap)

-- 12. L-goldbach-gas-fredholm-det-entire-bound
noncomputable def check_L_goldbach_gas_fredholm_det_entire_bound : Prop :=
  ∀ (a : ℕ → ℝ), (∀ n : ℕ, 0 ≤ a n) → Summable a → ∀ (k : ℕ) (s : Finset ℕ), (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) ≤ (∑' n : ℕ, a n) ^ k / (Nat.factorial k : ℝ)

-- 13. L-goldbach-gas-eilenberg-swindle-k0
noncomputable def check_L_goldbach_gas_eilenberg_swindle_k0 : Prop :=
  (∀ (R : Type) [CommRing R] (G : Type) [AddCommGroup G] (χ : LightCondMod R → G), (∀ X Y : LightCondMod R, Nonempty (X ≅ Y) → χ X = χ Y) → (∀ X Y : LightCondMod R, χ (CategoryTheory.Limits.biprod X Y) = χ X + χ Y) → ∀ X : LightCondMod R, χ X = 0) ∧ (∀ (R : Type) [CommRing R] [Nontrivial R] (m n : ℕ), Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n)

-- 14. L-goldbach-gas-padic-log-radius
noncomputable def check_L_goldbach_gas_padic_log_radius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]), Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p])) ↔ ‖x‖ < 1

-- 15. L-goldbach-gas-padic-exp-add-law
noncomputable def check_L_goldbach_gas_padic_exp_add_law : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x y : ℚ_[p]), ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → ‖y‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → let expP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, z ^ n / (Nat.factorial n : ℚ_[p]); expP (x + y) = expP x * expP y ∧ ‖expP x - 1‖ = ‖x‖

-- 16. L-goldbach-gas-padic-exp-log-inverse
noncomputable def check_L_goldbach_gas_padic_exp_log_inverse : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]), ‖x‖ < (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) → let expP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, z ^ n / (Nat.factorial n : ℚ_[p]); let logP (z : ℚ_[p]) : ℚ_[p] := ∑' n : ℕ, (-1 : ℚ_[p]) ^ n * z ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[p]); expP (logP x) = 1 + x ∧ logP (expP x - 1) = x

-- 17. L-goldbach-gas-padic-frobenius-lift-step
noncomputable def check_L_goldbach_gas_padic_frobenius_lift_step : Prop :=
  (∀ (p k : ℕ), p.Prime → 1 ≤ k → ∀ a b : ℤ, ((p : ℤ) ^ k ∣ a - b) → ((p : ℤ) ^ (k + 1) ∣ a ^ p - b ^ p)) ∧ (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → ∀ x y : ℤ_[p], ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ k → ‖x ^ p - y ^ p‖ ≤ (p : ℝ)⁻¹ ^ (k + 1))

-- 18. L-goldbach-gas-teichmuller-lift-padic
noncomputable def check_L_goldbach_gas_teichmuller_lift_padic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ ω : ℤ_[p] →* ℤ_[p], (∀ a : ℤ_[p], Filter.Tendsto (fun n : ℕ => a ^ (p ^ n)) Filter.atTop (nhds (ω a))) ∧ (∀ a : ℤ_[p], (ω a) ^ p = ω a) ∧ (∀ a : ℤ_[p], ‖ω a - a‖ < 1) ∧ (∀ a b : ℤ_[p], ‖a - b‖ < 1 → ω a = ω b)

-- 19. L-goldbach-gas-habiro-qpochhammer-taylor
noncomputable def check_L_goldbach_gas_habiro_qpochhammer_taylor : Prop :=
  ∀ n : ℕ, let Q : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ); (∀ k : ℕ, k < n → (Q.comp (Polynomial.X + 1)).coeff k = 0) ∧ (Q.comp (Polynomial.X + 1)).coeff n = (-1 : ℤ) ^ n * (Nat.factorial n : ℤ)

-- 20. L-goldbach-gas-habiro-diff-closure
noncomputable def check_L_goldbach_gas_habiro_diff_closure : Prop :=
  let Q (n : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j : Polynomial ℤ); (∀ a b : ℕ, Q a * Q b ∣ Q (a + b)) ∧ (∀ n : ℕ, Q n ∣ Polynomial.derivative (Q (2 * n)))

-- 21. L-goldbach-gas-scholze-real-add-deformation
noncomputable def check_L_goldbach_gas_scholze_real_add_deformation : Prop :=
  ∀ s : ℝ, 0 < s → ∃ φ : ℝ ≃* ℝ, (∀ x : ℝ, 0 ≤ x → φ x = x ^ (1 / s)) ∧ (∀ x : ℝ, φ (-x) = -φ x) ∧ (φ.symm (φ 1 + φ 1) = (2 : ℝ) ^ s) ∧ (∀ a b : ℝ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) ∧ ((∀ a b : ℝ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ↔ s ≤ 1)

-- 22. L-goldbach-gas-scholze-real-add-unique-power
noncomputable def check_L_goldbach_gas_scholze_real_add_unique_power : Prop :=
  ∀ φ : ℝ ≃* ℝ, Continuous φ → (∀ x : ℝ, 0 < x → 0 < φ x) → ∃ α : ℝ, 0 < α ∧ (∀ x : ℝ, 0 ≤ x → φ x = x ^ α) ∧ (∀ x : ℝ, φ (-x) = -φ x)

-- 23. L-goldbach-gas-scholze-real-tropical-limit
noncomputable def check_L_goldbach_gas_scholze_real_tropical_limit : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Filter.Tendsto (fun s : ℝ => (a ^ (1 / s) + b ^ (1 / s)) ^ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a b))

-- 24. L-goldbach-gas-padic-tate-h1dr-nonzero
noncomputable def check_L_goldbach_gas_padic_tate_h1dr_nonzero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], let f : PowerSeries ℚ_[p] := PowerSeries.mk (fun m : ℕ => if m + 1 = p ^ (Nat.log p (m + 1)) then (p : ℚ_[p]) ^ (Nat.log p (m + 1)) else 0); Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m f‖) Filter.atTop (nhds 0) ∧ (¬ ∃ F : PowerSeries ℚ_[p], Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m F‖) Filter.atTop (nhds 0) ∧ PowerSeries.derivative F = f) ∧ (∀ r : ℝ, 0 < r → r < 1 → ∃ F : PowerSeries ℚ_[p], Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m F‖ * r ^ m) Filter.atTop (nhds 0) ∧ PowerSeries.derivative F = f)
