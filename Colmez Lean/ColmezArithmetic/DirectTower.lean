import ColmezArithmetic.DirectSection

/-! # Uniform integral sections on a tower with transferred components -/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix Module Filter
open scoped Classical Matrix
namespace Colmez.ChosenBottom
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

variable (A₀ : CMModel (ω.comp j) S)

def TransferredPolarizations (a : ChosenBottom S ((ω.comp j).comp τ))
    (A₀ : CMModel (ω.comp j) S) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    ∃ B, M.Transfers B A₀ ∧ s.PolarizedAt M B

def TransferredImages (a : ChosenBottom S ((ω.comp j).comp τ))
    (A₀ : CMModel (ω.comp j) S) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    ∃ (d : s.LevelsData l) (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      M.Transfers B A₀ ∧
        Nonempty (s.Images hx l d (s.branch hx l hc) M B g A₀ (a.imageBudget a.charges))

set_option maxHeartbeats 3400000 in
theorem transferred_images (h : a.TransferredPolarizations A₀) : a.TransferredImages A₀ := by
  obtain ⟨V,hV⟩ := BottomFactor.finite_minimal a.F
  obtain ⟨U,hU⟩ := exists_uniform_geometric (ω := ω) (j := j) (τ := τ) a
  filter_upwards [h,Stage.mean_of_unit_readings (ω := ω) (j := j) (τ := τ) a V,
    a.fillingRoom,a.skewRoom,archSize a.Q_pos,Stage.eventually_half a,Stage.decay_range (a := a) U]
    with x hm hμ hf hr ha hfrac hd hx hc s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  obtain ⟨B,hAB,g,σ,hB,I,N,k,hmark,Q,⟨hdv⟩,J,hJ,C,emb,aux⟩ := hm s M
  obtain ⟨F,hF,_,e,P,_,_,hP⟩ := Stage.FinitePolarization.exists_principal Q hmark hdv emb aux
    (galoisClosureC B.L)
  have ht : M.Transfers (B.extend e) A₀ := by
    intro i k hi
    rw [B.extend_part e g i]
    exact hAB hi
  have hj := s.weil.some.j_eq
  obtain ⟨hi,hu⟩ := P.primitive_readings hP
  have hbound := hμ s M (B.extend e) (B.extendFock e g) F.val.toRingHom P.coefficient
    (P.rankOne hV hj) hi hu
  have hdeg : P.Control := by
    apply P.control_of_bound
    rw [show P.basisNorm = fun ρ => Real.log ‖P.coefficient ρ‖ from funext P.basisNorm_eq]
    exact hbound
  let D₀ := a.imageBudget a.charges
  have hsec := s.transferred_section hx l hc M D₀ hf hj ha A₀ _ _ _ _ P ht hdeg hP
  obtain ⟨R,f,hR,⟨w⟩⟩ := s.transferred_kernels hx l hc M D₀ (s.action hx l hc) U A₀ ha hf
    (fun _ _ => le_max_right _ _) (hfrac s l) hd hU hr hj s.weil.some.integral hsec
  exact ⟨s.levels hx l hc,R,f,hR,⟨s.kernel_images hx l hc _ M R f D₀ A₀ w⟩⟩

end Colmez.ChosenBottom
