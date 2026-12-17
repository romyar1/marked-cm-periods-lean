import Lib.PadicHodge.PeriodRings.Ainf
import Lib.General.Geometry.GaloisCovers

/-!
# A comparison of fields extending any two embeddings of the model field
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New Filter Topology Cardinal Complex

variable {p : ℕ} [Fact p.Prime]

theorem cardinal_Cp : #ℂ = #ℂ_[p] := by
  have hl : #(PadicAlgCl p) ≤ #ℂ_[p] :=
    mk_le_of_injective (UniformSpace.Completion.coeRingHom (α := PadicAlgCl p)).injective
  let l : (ℕ → PadicAlgCl p) → ℂ_[p] := fun f =>
    limUnder atTop (fun n => (f n : ℂ_[p]))
  have hs : Function.Surjective l := by
    intro x
    have hd : x ∈ closure (Set.range (fun a : PadicAlgCl p => (a : ℂ_[p]))) :=
      UniformSpace.Completion.denseRange_coe x
    obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hd
    choose f hf using hy
    have he : (fun n => (f n : ℂ_[p])) = y := funext hf
    exact ⟨f,by unfold l; rw [he]; exact ht.limUnder_eq⟩
  refine le_antisymm ((mk_complex_eq_mk_padicAlgCl (p := p)).le.trans hl)
    ((mk_le_of_surjective hs).trans ?_)
  simp [← mk_complex_eq_mk_padicAlgCl,mk_complex]

theorem exists_comparison {L : Type} [Field L] [Countable L] (σ : L →+* ℂ)
    (ι : L →+* PadicAlgCl p) : ∃ ξ : ℂ ≃+* ℂ_[p], ∀ x, ξ (σ x) = (ι x : ℂ_[p]) :=
  exists_ringEquiv_extend cardinal_Cp σ (UniformSpace.Completion.coeRingHom.comp ι)
    σ.injective (RingHom.injective _)

end Colmez.Local.FrameReading
