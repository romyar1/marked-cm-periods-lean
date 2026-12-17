import ColmezArithmetic.SeesawAway

/-!
# The finite zero term on arbitrary finite vectors

The spanning translates of the standard vacuum have finite images
by the mixed-model law. Moving the adapted point's finite part to
the input proves the assertion for the entire finite part.
-/
noncomputable section
open New New.Space New.Space.Splitting New.stdLattice New.WeilData New.Fock Matrix Prod
namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p)

unseal finitePart in
theorem adaptedProjection_finite (γ : G E s) (hγ : D.IsAdapted γ 1)
    {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    adaptedProjection D γ f ∈ W.finitePart := by
  obtain ⟨c, _, hc⟩ := hγ.slice_omega_vacElem
  have hsub : V.finitePart ≤ W.finitePart.comap (D.zeroTerm ∘L V.ω γ).toLinearMap := by
    rw [finitePart, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    change D.zeroTerm (V.ω γ (V.finHeisenbergOp t V.vacElem)) ∈ W.finitePart
    simp only [finHeisenbergOp, _root_.smul_apply, map_smul, omega_rho, mulVec_finVec,
      ← slice_zero, isMixedLaw_slice, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (rho_finVec_mem_finitePart _ vacElem_mem_finitePart)))
  have hmem := omega_mem_finitePart γ.2⁻¹ hf
  have hm := hsub hmem
  change D.zeroTerm (V.ω γ (V.ω (1, γ.2⁻¹) f)) ∈ W.finitePart at hm
  rw [← adaptedProjection_move D γ hmem, rep_apply_apply] at hm
  simpa [mk_one_one] using hm

def translatedProjection (τ : n → 𝔸f E) : 𝒮 V →ₗ[ℂ] 𝒮 W :=
  (finiteProjection D ∘L V.finHeisenbergOp τ).toLinearMap

theorem translatedProjection_finite (τ : n → 𝔸f E) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    translatedProjection D τ f ∈ W.finitePart :=
  adaptedProjection_finite D _ (D.exists_isAdapted_and_frame_eq 1).choose_spec.1
    (finHeisenbergOp_mem_finitePart τ hf)

end Colmez.Seesaw
