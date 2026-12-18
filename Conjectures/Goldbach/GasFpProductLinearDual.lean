import Mathlib

theorem Conjectures.Goldbach.GasFpProductLinearDual : (∀ (p : ℕ) [Fact p.Prime] [TopologicalSpace (ZMod p)] [DiscreteTopology (ZMod p)] (I : Type) (f : (I → ZMod p) →ₗ[ZMod p] ZMod p), Continuous f → ∃ s : Finset I, ∃ c : I → ZMod p, ∀ x : I → ZMod p, f x = ∑ i ∈ s, c i * x i) := by
  intro p _ _ _ I f hf
  classical
  have hopen : IsOpen (f ⁻¹' ({0} : Set (ZMod p))) :=
    hf.isOpen_preimage {0} (isOpen_discrete _)
  have hmem : (0 : I → ZMod p) ∈ f ⁻¹' ({0} : Set (ZMod p)) := by
    simp
  rw [isOpen_pi_iff] at hopen
  obtain ⟨s, u, hu, hsub⟩ := hopen 0 hmem
  let e : I → (I → ZMod p) := fun i => Pi.single i (1 : ZMod p)
  refine ⟨s, fun i => f (e i), fun x => ?_⟩
  let y : I → ZMod p := x - ∑ i ∈ s, x i • e i
  have hy_mem : y ∈ Set.pi (↑s : Set I) u := by
    intro j hj
    have hyj : y j = 0 := by
      simp [y, e, Finset.sum_apply, Pi.single_apply, Finset.mem_coe.mp hj]
    rw [hyj]
    exact (hu j hj).2
  have hfy : f y = 0 := by
    have := hsub hy_mem
    simpa using this
  have hfx : f x = f (∑ i ∈ s, x i • e i) := by
    have : f x - f (∑ i ∈ s, x i • e i) = 0 := by
      rw [← map_sub]
      exact hfy
    exact sub_eq_zero.mp this
  rw [hfx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
