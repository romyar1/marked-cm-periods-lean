import ColmezArithmetic.SeparationVacuumTate

/-!
# Descent of the generator from a bottom Tate idele

Compatibility of the finite additive character with the trace
identifies the cyclotomic units in the two fields. The norm
identity then forces the polarized multiplier to be diagonal
over the bottom field.
-/
noncomputable section
open New New.stdLattice NumberField Algebra
open scoped Classical
namespace Colmez.Vacuum
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private theorem trace_character (a : E) :
    ∀ x : 𝔸f F, ψf E (algebraMap E (𝔸f E) a * finAdeleIncl F E x) =
      ψf F (algebraMap F (𝔸f F) (trace F E a) * x) := by
  apply denseRange_algebraMap_finAdele.eq
  intro b
  change ψf E (algebraMap E (𝔸f E) a * adeleMap (algebraMap F E) (algebraMap F (𝔸f F) b)) = _
  rw [adeleMap_algebraMap,← map_mul,← map_mul,ψf_coe,ψf_coe,← trace_trace (R := ℚ) (S := F)
    (T := E),mul_comm a,← smul_def,map_smul,smul_eq_mul,mul_comm]

theorem cyclotomic_inclusion (σ : ℂ ≃+* ℂ) :
    finAdeleIncl F E (cyclotomic F σ).val.val = (cyclotomic E σ).val.val := by
  apply eq_of_forall_ψf_mul_eq
  apply denseRange_algebraMap_finAdele.eq
  intro a
  apply Subtype.ext
  rw [trace_character F E,mul_comm _ (cyclotomic E σ).val.val,
    mul_comm _ (cyclotomic F σ).val.val,← map_additive,← map_additive,
    ψf_coe,ψf_coe,trace_trace]

end Colmez.Vacuum

namespace Colmez.Vacuum.Tate
variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    [W : WeilData E] {σ : ℂ ≃+* ℂ} (T : Tate E σ)

theorem norm_descends [IsGalois F E] {u : (𝔸f F)ˣ} (hu : finAdeleIncl F E u.val = T.u.val) :
    ∃ t : F, algebraMap F E t = T.t ∧
      u.val * star u.val = (cyclotomic F σ).val.val * algebraMap F (𝔸f F) t := by
  have h : finAdeleIncl F E (u.val * star u.val) =
      finAdeleIncl F E (cyclotomic F σ).val.val * algebraMap E (𝔸f E) T.t := by
    rw [map_mul,cyclotomic_inclusion]
    change finAdeleIncl F E u.val * adeleMap (algebraMap F E) (star u.val) = _
    rw [adeleMap_star]
    change finAdeleIncl F E u.val * star (finAdeleIncl F E u.val) = _
    rw [hu,T.norm]
  have hall (z : 𝔸f F) (g : E ≃ₐ[F] E) :
      adeleMap g (finAdeleIncl F E z) = finAdeleIncl F E z :=
    mem_range_finAdeleIncl_iff.mp ⟨z,rfl⟩ g
  have ht : T.t ∈ Set.range (algebraMap F E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have hh := congrArg (adeleMap (g : E →+* E)) h
    rw [hall,map_mul (adeleMap (g : E →+* E)),hall,adeleMap_algebraMap,h] at hh
    have hx : IsUnit (finAdeleIncl F E (cyclotomic F σ).val.val) :=
      ((cyclotomic F σ).isUnit.map (Ô F).subtype).map (finAdeleIncl F E)
    exact (algebraMap E (𝔸f E)).injective (hx.mul_right_inj.mp hh.symm)
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,ht,adeleMap_injective (algebraMap F E) ?_⟩
  rw [map_mul (adeleMap (algebraMap F E)) (cyclotomic F σ).val.val,adeleMap_algebraMap,ht]
  exact h

end Colmez.Vacuum.Tate
