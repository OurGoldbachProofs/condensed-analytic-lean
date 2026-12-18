import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- 1. L-goldbach-gas-prodz-shift-iso
noncomputable def check_L_goldbach_gas_prodz_shift_iso : Prop :=
  let Z := CategoryTheory.MonoidalCategory.tensorUnit LightCondAb; let D := CategoryTheory.Discrete.functor (fun _ : ℕ => Z); let prodZ := CategoryTheory.Limits.limit D; let π (n : ℕ) : prodZ ⟶ Z := CategoryTheory.Limits.limit.π D ⟨n⟩; let R : prodZ ⟶ prodZ := CategoryTheory.Limits.limit.lift D (CategoryTheory.Limits.Cone.mk prodZ (CategoryTheory.Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k))); CategoryTheory.IsIso (CategoryTheory.CategoryStruct.id prodZ - R)

-- 2. L-goldbach-gas-nullseq-to-prodz-intertwine
noncomputable def check_L_goldbach_gas_nullseq_to_prodz_intertwine : Prop :=
  let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let pt (k : ℕ) : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.some k : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free ℤ); let Z := F.obj (LightProfinite.of PUnit); let i := F.map ι; let shiftFun : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty := fun x => match x with | OnePoint.infty => OnePoint.infty | OnePoint.some n => OnePoint.some (n + 1); let hcont : Continuous shiftFun := (LightProfinite.continuous_iff_convergent shiftFun).mpr (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1)); let S : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨shiftFun, hcont⟩; let hιS : CategoryTheory.CategoryStruct.comp ι S = ι := CategoryTheory.ConcreteCategory.hom_ext _ _ (fun _ => rfl); let hcond : CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) = 0 := (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (CategoryTheory.Limits.cokernel.π i)) ((F.map_comp ι S).symm.trans (congrArg F.map hιS))).trans (CategoryTheory.Limits.cokernel.condition i)); let P := CategoryTheory.Limits.cokernel i; let shiftP := CategoryTheory.Limits.cokernel.desc i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) hcond; let D := CategoryTheory.Discrete.functor (fun _ : ℕ => Z); let prodZ := CategoryTheory.Limits.limit D; let π (n : ℕ) : prodZ ⟶ Z := CategoryTheory.Limits.limit.π D ⟨n⟩; let R : prodZ ⟶ prodZ := CategoryTheory.Limits.limit.lift D (CategoryTheory.Limits.Cone.mk prodZ (CategoryTheory.Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k))); ∃ η : P ⟶ prodZ, CategoryTheory.CategoryStruct.comp shiftP η = CategoryTheory.CategoryStruct.comp η R ∧ ∀ k m : ℕ, CategoryTheory.CategoryStruct.comp (F.map (pt k)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π i) (CategoryTheory.CategoryStruct.comp η (π m))) = if k = m then CategoryTheory.CategoryStruct.id Z else 0

-- 3. L-goldbach-gas-solidification-nullseq
noncomputable def check_L_goldbach_gas_solidification_nullseq : Prop :=
  let ι : LightProfinite.of PUnit ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨fun _ => (OnePoint.infty : LightProfinite.NatUnionInfty), continuous_const⟩; let F := CategoryTheory.Functor.comp lightProfiniteToLightCondSet (LightCondensed.free ℤ); let i := F.map ι; let shiftFun : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty := fun x => match x with | OnePoint.infty => OnePoint.infty | OnePoint.some n => OnePoint.some (n + 1); let hcont : Continuous shiftFun := (LightProfinite.continuous_iff_convergent shiftFun).mpr (((LightProfinite.continuous_iff_convergent (id : LightProfinite.NatUnionInfty → LightProfinite.NatUnionInfty)).mp continuous_id).comp (Filter.tendsto_add_atTop_nat 1)); let S : LightProfinite.NatUnionInfty ⟶ LightProfinite.NatUnionInfty := CategoryTheory.ConcreteCategory.ofHom ⟨shiftFun, hcont⟩; let hιS : CategoryTheory.CategoryStruct.comp ι S = ι := CategoryTheory.ConcreteCategory.hom_ext _ _ (fun _ => rfl); let hcond : CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) = 0 := (CategoryTheory.Category.assoc _ _ _).symm.trans ((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (CategoryTheory.Limits.cokernel.π i)) ((F.map_comp ι S).symm.trans (congrArg F.map hιS))).trans (CategoryTheory.Limits.cokernel.condition i)); let P := CategoryTheory.Limits.cokernel i; let shiftP := CategoryTheory.Limits.cokernel.desc i (CategoryTheory.CategoryStruct.comp (F.map S) (CategoryTheory.Limits.cokernel.π i)) hcond; let solidOp := CategoryTheory.CategoryStruct.id P - shiftP; let prodZ := CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor (fun _ : ℕ => CategoryTheory.MonoidalCategory.tensorUnit LightCondAb)); ∃ η : P ⟶ prodZ, ∀ M : LightCondAb, CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre solidOp).app M) → CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.pre η).app M)

-- 4. L-goldbach-gas-solid-limit-reduces-to-base
noncomputable def check_L_goldbach_gas_solid_limit_reduces_to_base : Prop :=
  (∀ (R : Type 1) [Ring R] (J : Type) [CategoryTheory.SmallCategory J] (F : CategoryTheory.Functor J (CondensedMod.{0} R)), (∀ j : J, CondensedMod.IsSolid R (F.obj j)) → CondensedMod.IsSolid R (CategoryTheory.Limits.limit F)) ∧ (∀ (R : Type 1) [Ring R], CondensedMod.IsSolid R ((Condensed.profiniteFree R).obj (Profinite.of PUnit)) → ∀ S : Profinite.{0}, CondensedMod.IsSolid R ((Condensed.profiniteSolid R).obj S))

-- 5. L-goldbach-gas-profinite-solid-is-prod
noncomputable def check_L_goldbach_gas_profinite_solid_is_prod : Prop :=
  ∀ (R : Type 1) [CommRing R] (S : Profinite.{0}) (I : Type), Module.Basis I R (LocallyConstant S R) → Nonempty (CategoryTheory.Iso ((Condensed.profiniteSolid R).obj S) (CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor (fun _ : I => (Condensed.profiniteFree R).obj (Profinite.of PUnit)))))

-- 6. L-goldbach-gas-fp-product-linear-dual
noncomputable def check_L_goldbach_gas_fp_product_linear_dual : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [TopologicalSpace (ZMod p)] [DiscreteTopology (ZMod p)] (I : Type) (f : (I → ZMod p) →ₗ[ZMod p] ZMod p), Continuous f → ∃ s : Finset I, ∃ c : I → ZMod p, ∀ x : I → ZMod p, f x = ∑ i ∈ s, c i * x i

-- 7. L-goldbach-gas-mathlib-solid-fp-base
noncomputable def check_L_goldbach_gas_mathlib_solid_fp_base : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], CondensedMod.IsSolid (ULift.{1} (ZMod p)) ((Condensed.profiniteFree (ULift.{1} (ZMod p))).obj (Profinite.of PUnit))

-- 8. L-goldbach-gas-specker-theorem-int
noncomputable def check_L_goldbach_gas_specker_theorem_int : Prop :=
  ∀ f : (ℕ → ℤ) →+ ℤ, (∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (Pi.single n 1) = 0) ∧ ∀ a : ℕ → ℤ, f a = ∑' n : ℕ, f (Pi.single n 1) * a n

-- 9. L-goldbach-gas-mathlib-solid-int-base
noncomputable def check_L_goldbach_gas_mathlib_solid_int_base : Prop :=
  CondensedMod.IsSolid (ULift.{1} ℤ) ((Condensed.profiniteFree (ULift.{1} ℤ)).obj (Profinite.of PUnit))

-- 10. L-goldbach-gas-nuclear-is-compact
noncomputable def check_L_goldbach_gas_nuclear_is_compact : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : E →L[ℝ] E) (φ : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → E), Summable (fun n : ℕ => ‖φ n‖ * ‖y n‖) → (∀ x : E, f x = ∑' n : ℕ, φ n x • y n) → IsCompactOperator f

-- 11. L-goldbach-gas-compact-fredholm-ker-range
noncomputable def check_L_goldbach_gas_compact_fredholm_ker_range : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E), IsCompactOperator T → FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E - T).toLinearMap) ∧ IsClosed (Set.range (ContinuousLinearMap.id ℝ E - T))

-- 12. L-goldbach-gas-compact-fredholm-coker
noncomputable def check_L_goldbach_gas_compact_fredholm_coker : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E), IsCompactOperator T → FiniteDimensional ℝ (E ⧸ LinearMap.range (ContinuousLinearMap.id ℝ E - T).toLinearMap)

-- 13. L-goldbach-gas-nakayama-surj-lift
noncomputable def check_L_goldbach_gas_nakayama_surj_lift : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Function.Surjective (algebraMap A B) → RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A) → ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ) (uB : (Fin r → B) →ₗ[B] TensorProduct A B M), Function.Surjective uB → ∃ u : (Fin r → A) →ₗ[A] M, Function.Surjective u ∧ ∀ i : Fin r, TensorProduct.tmul A (1 : B) (u (Pi.single i 1)) = uB (Pi.single i 1)

-- 14. L-goldbach-gas-schanuel-flat-ker-zero
noncomputable def check_L_goldbach_gas_schanuel_flat_ker_zero : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Function.Surjective (algebraMap A B) → RingHom.ker (algebraMap A B) ≤ Ideal.jacobson (⊥ : Ideal A) → ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] [Module.Flat A M] (r : ℕ) (u : (Fin r → A) →ₗ[A] M), Function.Surjective u → Function.Injective (LinearMap.lTensor B u) → Function.Bijective u

-- 15. L-goldbach-gas-pbanach-subadd-gaseous-in-lp
noncomputable def check_L_goldbach_gas_pbanach_subadd_gaseous_in_lp : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p) ∧ (∀ (l C : ℝ) (a : ℕ → ℝ), 0 < l → l < 1 → 0 ≤ C → (∀ n : ℕ, |a n| ≤ C * l ^ n) → Summable (fun n : ℕ => |a n| ^ p))

-- 16. L-goldbach-gas-lp-escapes-gaseous
noncomputable def check_L_goldbach_gas_lp_escapes_gaseous : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → Summable (fun n : ℕ => |((n : ℝ) + 1) ^ (-(2 / p))| ^ p) ∧ ∀ l : ℝ, 0 < l → l < 1 → ¬ ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1) ^ (-(2 / p))| ≤ C * l ^ n

-- 17. L-goldbach-gas-blaschke-bounded-holomorphic
noncomputable def check_L_goldbach_gas_blaschke_bounded_holomorphic : Prop :=
  ∀ N : ℕ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ (∀ k : ℕ, N ≤ k → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) = 0) ∧ (∀ k : ℕ, k < N → f ((1 - ((2 : ℝ)⁻¹) ^ (k + 1) : ℝ) : ℂ) ≠ 0)

-- 18. L-goldbach-gas-bounded-disk-cauchy-tempered
noncomputable def check_L_goldbach_gas_bounded_disk_cauchy_tempered : Prop :=
  ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) → ∃ P : PowerSeries ℂ, (∀ m : ℕ, ‖PowerSeries.coeff m P‖ ≤ M) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ => PowerSeries.coeff m P * z ^ m) (f z)

-- 19. L-goldbach-gas-vanishing-chain-nonnoetherian
noncomputable def check_L_goldbach_gas_vanishing_chain_nonnoetherian : Prop :=
  ∀ (S : Subring (PowerSeries ℂ)), (∀ f : PowerSeries ℂ, f ∈ S ↔ ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ C * ((m : ℝ) + 1) ^ k) → ∀ (z : ℕ → ℂ), (∀ k : ℕ, ‖z k‖ < 1) → ∀ (b : ℕ → S), (∀ N k : ℕ, (N ≤ k → (∑' m : ℕ, PowerSeries.coeff m (b N : PowerSeries ℂ) * (z k) ^ m) = 0) ∧ (k < N → (∑' m : ℕ, PowerSeries.coeff m (b N : PowerSeries ℂ) * (z k) ^ m) ≠ 0)) → ¬ IsNoetherianRing S

-- 20. L-goldbach-gas-r1lim-mittag-leffler
noncomputable def check_L_goldbach_gas_r1lim_mittag_leffler : Prop :=
  ∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n), (∀ n, Function.Surjective (f n)) → Function.Surjective (fun (a : ∀ n, A n) (n : ℕ) => a n - f n (a (n + 1)))

-- 21. L-goldbach-gas-r1lim-padic-nonzero
noncomputable def check_L_goldbach_gas_r1lim_padic_nonzero : Prop :=
  ∀ p : ℕ, 2 ≤ p → ¬ Function.Surjective (fun (a : ℕ → ℤ) (n : ℕ) => a n - (p : ℤ) * a (n + 1))

-- 22. L-goldbach-gas-deninger-frobenius-rescaling
noncomputable def check_L_goldbach_gas_deninger_frobenius_rescaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (v : K → ℝ), (∀ x y : K, v (x * y) = v x * v y) → ∀ (k : ℕ) (x : K), v ((frobenius K p)^[k] x) = (v x) ^ (p ^ k)

-- 23. L-goldbach-gas-deninger-rat-rigidity
noncomputable def check_L_goldbach_gas_deninger_rat_rigidity : Prop :=
  ∀ (φ : ℚ →+* ℚ) (t : ℝ), 0 < t → (∀ x : ℚ, (|φ x| : ℝ) = (|x| : ℝ) ^ t) → φ = RingHom.id ℚ ∧ t = 1

-- 24. L-goldbach-gas-berkovich-power-flow-action
noncomputable def check_L_goldbach_gas_berkovich_power_flow_action : Prop :=
  (∀ (R : Type) [CommRing R] (v : R → ℝ), v 0 = 0 → v 1 = 1 → (∀ x, 0 ≤ v x) → (∀ x y, v (x * y) = v x * v y) → (∀ x y, v (x + y) ≤ max (v x) (v y)) → ∀ t : ℝ, 0 < t → (v 0) ^ t = 0 ∧ (v 1) ^ t = 1 ∧ (∀ x, 0 ≤ (v x) ^ t) ∧ (∀ x y, (v (x * y)) ^ t = (v x) ^ t * (v y) ^ t) ∧ (∀ x y, (v (x + y)) ^ t ≤ max ((v x) ^ t) ((v y) ^ t))) ∧ (∀ t : ℝ, 0 < t → ((∀ a b : ℤ, (|(a + b : ℤ)| : ℝ) ^ t ≤ (|a| : ℝ) ^ t + (|b| : ℝ) ^ t) ↔ t ≤ 1))

-- 25. L-goldbach-gas-scholze-add-forbids-prime-perm
noncomputable def check_L_goldbach_gas_scholze_add_forbids_prime_perm : Prop :=
  ∀ φ : ℤ ≃* ℤ, (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) ↔ (∀ n : ℤ, |φ n| = |n|)

-- 26. L-goldbach-gas-scholze-add-sign-flip-exotic
noncomputable def check_L_goldbach_gas_scholze_add_sign_flip_exotic : Prop :=
  ∃ φ : ℤ ≃* ℤ, φ.symm (φ 1 + φ 1) = -2 ∧ ∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|

-- 27. L-goldbach-gas-scholze-add-positivity-rigid
noncomputable def check_L_goldbach_gas_scholze_add_positivity_rigid : Prop :=
  ∀ φ : ℤ ≃* ℤ, (∀ a b : ℤ, |φ.symm (φ a + φ b)| ≤ |a| + |b|) → (∀ a b : ℤ, 0 < a → 0 < b → 0 < φ.symm (φ a + φ b)) → φ = MulEquiv.refl ℤ
