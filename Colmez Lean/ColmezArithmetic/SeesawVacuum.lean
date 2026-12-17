import ColmezArithmetic.SeesawFrames
import Lib.Weil.Construction.VacuumProjections
import Lib.Weil.MixedModel.ZeroTerm

/-!
# The finite projection at the vacuum

Choose an adapted frame at infinity. Its vacuum has an explicit slice,
so the projection is nonzero on the finite part. The integral lift
and the translation law force nonvanishing already at the vacuum.
Uniqueness of the line with the resulting periods identifies it with
the finite Weil transform for the neighboring lattice.

This argument uses the adapted slice calculation of `Lib.Weil` and
the strategy of Axiom Math's `New.UpperBound.Seesaw.EdgePairEvaluation`
for finite projection. The integral frame and the real vector are kept
as parameters.
-/

noncomputable section

open New New.Space New.Space.Splitting New.stdLattice New.WeilData New.Fock Matrix Prod

namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p) (γ : G E s)

/-- Projection with the real part of a chosen adapted point. -/
def adaptedProjection : 𝒮 V →L[ℂ] 𝒮 W :=
  insertZero D (realWeil (blockU γ.1) Fock.vacVector)

/-- On finite vectors only a finite Weil translate of the input is
needed when moving the real component into the zero term. -/
theorem adaptedProjection_move {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    adaptedProjection D γ (V.ω (1, γ.2) f) = D.zeroTerm (V.ω γ f) := by
  have h : V.integrated Fock.vacVector f = f := projReal_eq_self_of_mem_finitePart hf
  change D.zeroTerm (V.integrated (realWeil (blockU γ.1) Fock.vacVector)
    (V.ω (1, γ.2) f)) = _
  rw [← V.omega_integrated γ Fock.vacVector f, h]

unseal finitePart in
/-- The projected vacuum belongs to the finite part. -/
theorem adaptedProjection_mem (hγ : D.IsAdapted γ 1) :
    adaptedProjection D γ V.vacElem ∈ W.finitePart := by
  obtain ⟨c, _, hc⟩ := hγ.slice_omega_vacElem
  have hgen (t : n → 𝔸f E) :
      D.zeroTerm (V.ω γ (V.finHeisenbergOp t V.vacElem)) ∈ W.finitePart := by
    simp only [finHeisenbergOp, _root_.smul_apply, map_smul, omega_rho, mulVec_finVec,
      ← slice_zero, isMixedLaw_slice, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (rho_finVec_mem_finitePart _ vacElem_mem_finitePart)))
  have hsub : V.finitePart ≤ W.finitePart.comap (D.zeroTerm ∘L V.ω γ).toLinearMap := by
    rw [finitePart, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact hgen t
  have hmem := omega_mem_finitePart γ.2⁻¹ (vacElem_mem_finitePart (V := V))
  have hm := hsub hmem
  change D.zeroTerm (V.ω γ (V.ω (1, γ.2⁻¹) V.vacElem)) ∈ W.finitePart at hm
  rw [← adaptedProjection_move D γ hmem, rep_apply_apply] at hm
  simpa [mk_one_one] using hm

/-- The adapted slice at zero furnishes a nonzero value on a finite
input before any lattice calculation. -/
theorem adaptedProjection_test (hγ : D.IsAdapted γ 1) :
    adaptedProjection D γ (V.ω (1, γ.2) V.vacElem) ≠ 0 := by
  obtain ⟨c, hc, he⟩ := hγ.slice_omega_vacElem
  have hw : W.vacElem ≠ 0 := by
    intro hh
    simpa [hh] using W.dataInner_vacElem_vacElem
  rw [adaptedProjection_move D γ vacElem_mem_finitePart, ← slice_zero, he]
  simpa [vacuumFn] using smul_ne_zero hc hw

variable (g : Gf E m) (C : Matrix p m (𝔸f E))

unseal finitePart in
/-- The corrected displacement formula prevents the projection from
vanishing on the vacuum alone. -/
theorem adaptedProjection_ne (hγ : D.IsAdapted γ 1)
    (hB : IsIntMatrix (Ô E) (frameLift D g C)) :
    adaptedProjection D γ V.vacElem ≠ 0 := by
  intro h
  apply adaptedProjection_test D γ hγ
  have hk : V.finitePart ≤ LinearMap.ker (adaptedProjection D γ).toLinearMap := by
    rw [finitePart, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    change adaptedProjection D γ (V.finHeisenbergOp t V.vacElem) = 0
    rcases insertZero_translate D g C (realWeil (blockU γ.1) Fock.vacVector) hB t with
      hzero | ⟨ξ, _, hξ⟩
    · exact hzero
    unfold adaptedProjection at *
    rw [hξ, h, map_zero, smul_zero]
  exact hk (omega_mem_finitePart γ.2 vacElem_mem_finitePart)

/-- The projected vector lies on the precise Weil line for the
neighboring lattice, with nonzero scalar. -/
theorem adaptedProjection_line (hγ : D.IsAdapted γ 1)
    (hB : IsIntMatrix (Ô E) (frameLift D g C)) :
    ∃ c ≠ (0 : ℂ), adaptedProjection D γ V.vacElem = c • W.ω (1, g) W.vacElem := by
  obtain ⟨c, hc⟩ := exists_eq_smul_omega_vacElem (g := g) (adaptedProjection_mem D γ hγ)
    (fun _ ht ↦ insertZero_period D g C _ hB ht)
  refine ⟨c, fun hz ↦ adaptedProjection_ne D γ g C hγ hB ?_, hc⟩
  rw [hc, hz, zero_smul]

end Colmez.Seesaw
