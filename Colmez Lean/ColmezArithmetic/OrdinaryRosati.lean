import ColmezArithmetic.OrdinaryRing
import ColmezArithmetic.LocalColumns

/-!
# Unit separation of the actual Rosati eigenvalues at ordinary primes
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

omit [IsGalois ℚ K] in
theorem label_mem (v : InfinitePlace s.L) : s.label M v ∈ s.localType M := by
  change (ω.comp M.ι).comp (s.label M v) ∈ (s.field.induce S).val
  rw [s.label_spec]
  exact s.represents v

def valueAt (v : InfinitePlace s.L) (z : 𝓞 s.L) : ℂ_[p.val] :=
  (s.restricted M B p ι (s.label M v z) : PadicAlgCl p.val)

def dualValueAt (v : InfinitePlace s.L) (z : 𝓞 s.L) : ℂ_[p.val] :=
  (s.restricted M B p ι (dualLabel (s.label M v) z) : PadicAlgCl p.val)

omit [IsGalois ℚ K] in
/-- The two labels are on opposite sides of the CM type. At an
unramified prime equality on residues would imply equality of labels.
The separating element is allowed to depend on both marks. -/
theorem rosati_unit (hp : ¬p.val ∣ a.Q) (v w : InfinitePlace s.L) :
    ∃ z : 𝓞 s.L, ‖s.valueAt M B p ι v z - s.dualValueAt M B p ι w z‖ = 1 := by
  let ρ := s.label M v
  let ρ' := dualLabel (s.label M w)
  let ψ := s.restricted M B p ι
  have hne : ρ' ≠ ρ := by
    have hmem : ρ' ∉ s.localType M :=
      (dualLabel_mem (ω.comp M.ι) (s.field.induce S) (s.label M w)).mpr (s.label_mem M w)
    exact fun h => hmem (h.symm ▸ s.label_mem M v)
  have hnot : ρ' ∉ residueFiber ρ p ψ 0 := by
    rw [residueFiber_singleton ρ p ψ 0 (s.good_unramified p (ψ.comp ρ.toRingHom) hp)]
    simpa using hne
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 s.L, 1 ≤ ‖ψ (ρ' z - ρ z)‖ := by
    by_contra! h
    exact hnot (mem_filter.mpr ⟨mem_univ _, fun z => by simpa using h z⟩)
  refine ⟨z, ?_⟩
  change ‖(ψ (ρ z) : ℂ_[p.val]) - (ψ (ρ' z) : ℂ_[p.val])‖ = 1
  rw [norm_sub_rev, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, ← map_sub]
  apply le_antisymm _ hz
  rw [map_sub, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg]
  exact
    (max_le (norm_le_one_of_isIntegral (ψ.comp ρ'.toRingHom) z.prop)
      (norm_le_one_of_isIntegral (ψ.comp ρ.toRingHom) z.prop))

end Colmez.ChosenBottom.Stage
