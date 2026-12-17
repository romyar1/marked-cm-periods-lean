import ColmezArithmetic.TerminalPathGauge

/-!
# One-edge integrality at integral pairs of adelic points

The two rational moves are independent. After weak approximation the
two gauges are ordinary sup norms. Kernel equivariance transports the
matrix estimate back to arbitrary pairs of adelic points.
-/
noncomputable section
open New New.Kernel NumberField Finset
open scoped Classical
namespace Colmez.LiftSum

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))


variable {N : ℕ} [Fact N.Prime] [PadicPlace N]


def IntegralEntries (i : ℕ) (d : S i) : Prop :=
  ∀ g ∈ integralAbove (E := E) (n i) N, ∀ h ∈ integralAbove (n (i+1)) N,
    ∀ j u, ‖ιₚ ((k i).jetMap ((k i).ω (g,h) d) (Pi.single j 1) u)‖ ≤ 1

private theorem integral_map {I J : Type} [DecidableEq I] [Fintype I]
    (A : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (hA : ∀ i j, ‖ιₚ (A (Pi.single i 1) j)‖ ≤ 1)
    (v : I → ℂ) (hv : ∀ i, ‖ιₚ (v i)‖ ≤ 1) (j : J) : ‖ιₚ (A v j)‖ ≤ 1 := by
  have he : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  nth_rw 1 [he]
  rw [map_sum,Finset.sum_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hA i j)

set_option maxHeartbeats 850000 in
theorem unit_of_entries (i : ℕ) {d : S i} (hd : IntegralEntries (N := N) k i d) :
    UnitJet (N := N) k i d := by
  intro g h v hv
  obtain ⟨γ,hγ,_⟩ := exists_mul_mem_integralAbove N g 1
  obtain ⟨δ,hδ,_⟩ := exists_mul_mem_integralAbove N h 1
  have hin := (weylGauge_le_one_iff ((stdSpace E (n i)).weightRep κ (e i) γ v) hγ).mp
    (by rw [weylGauge_embFin]; exact hv)
  have hout := (weylGauge_le_one_iff (e := e (i+1))
    ((k i).jetMap ((k i).ω (_,_) d) ((stdSpace E (n i)).weightRep κ (e i) γ v)) hδ).mpr
    (integral_map _ (hd _ hγ _ hδ) _ hin)
  rw [← Prod.mk_mul_mk,← Kernel.omega_omega] at hout
  have he := (k i).equivariant γ δ ((k i).ω (g,h) d) v
  rw [← weylGauge_embFin h δ, ← he]
  exact hout

end Colmez.LiftSum
