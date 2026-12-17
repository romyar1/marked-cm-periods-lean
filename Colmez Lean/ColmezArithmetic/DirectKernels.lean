import ColmezArithmetic.DirectDescent

/-! # Short independent columns for a fixed transferred height -/
noncomputable section
open New NumberField SharedLean.CM Matrix Module Filter
open scoped Classical Matrix
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (A₀ : CMModel (ω.comp j) S) (ha : ArchSize a.Q x) (hf : a.FillingRoom x)

set_option maxHeartbeats 1200000 in
def TransferredSection : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀))),
    let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
    M.Transfers B A₀ ∧ s.LevelOneSection M B g σ₀ c ∧ s.RowInput hx l hc hf u ha C ∧
      s.IntegerExtension hx l hc M D₀ B g u σ₀ (c σ₀) C

set_option maxHeartbeats 2800000 in
theorem transferred_kernels (hcost : CoversFixed D₀) (hfrac : 1 / 2 ≤ s.fractionKept l)
    (hd : DecayRange a U x) (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (hr : a.SkewRoom x) (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : W.α⁻¹.val ∈ Ô s.L)
    (hm : s.TransferredSection hx l hc M D₀ u A₀ ha hf) :
    ∃ (N : CMModel (ω.comp M.ι) (s.field.induce S)) (f : N.Fock),
      M.Transfers N A₀ ∧ Nonempty (s.KernelImages hx l hc (s.levels hx l hc) M N f D₀) := by
  obtain ⟨B,g,σ₀,c,t,hAB,hs,hq,he⟩ := hm
  have hb := s.bottom_of_level_one M B g σ₀ c hs
  have hv := s.primitive_of_single M B g σ₀ c U
    (s.single_of_geometric M B g σ₀ c U (hU s M B g σ₀ c hb))
  have h₀ := (s.primitive_section M B g σ₀ c U hv hj).1
  obtain ⟨q⟩ := s.kernel_of_initial hx l hc hf u ha _ hr hj hi
    (s.initial_of_standard hx l hc hf u ha _ hr hj hi (s.standard_of_row hx l hc hf u ha _ hq))
  obtain ⟨p,z,eq⟩ := s.seesaw_of_pairing hx l hc u ha _ q
  let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
  have v := s.period_of_sums hx l hc ha p u C z eq
  obtain ⟨_,r,φ,hh,hφ,hlin⟩ := s.rank_short hx l hc u ha hfrac C
    (s.comparison_of_period hx l hc u _ ha v)
  obtain ⟨N,f,w,hN,hw⟩ := s.descend_eigen hx l hc M D₀ B g u U σ₀ A₀ c t hAB h₀ hd hU he r φ hφ hlin
  exact ⟨N,f,hN,⟨s.kernel_of_realization hx l hc M N f D₀ U φ w hcost hd hj hh
    (fun i => (hφ i).2) hw⟩⟩

end Stage
end Colmez.ChosenBottom
