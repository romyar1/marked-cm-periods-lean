import ColmezArithmetic.BostLinearLower
import ColmezArithmetic.BostLinearSection

/-!
# Uniform supremum of the conjugate product section

The finite bottom factors give a common Gaussian rate. The logarithmic
packing cost is at most a constant times the complex dimension. The
supremum below is taken in the unitary realization of the Weil space,
so the Gaussian factor is already included in the norm.
-/

noncomputable section
open New New.Space New.stdLattice NumberField SharedLean.CM Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {c : (B.L →+* ℂ) → ℂ} {D : Finset a.F}

/-- The same transport gives Galois comparison on the primitive jets
and a bound on every finite move and translate on the product space. -/
def MovedBound (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [WeilData s.L] (σ₀ : B.L →+* ℂ) (c₀ : ℂ) (u : (B.L →+* ℂ) → ℝ)
    (C : ℝ) (ρ : ℂ ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  let σ := ρ.toRingHom.comp σ₀
  let V := stdSpace s.L n
  ∃ T : Tate s.L ρ,
    let _ := T.weil s.units_for_tate
    let V' := stdSpace (Fibre s.L ρ) n
    ∃ L : 𝒮 V →ₛₗ[ρ.toRingHom] 𝒮 V',
      V.ScalesTranslationsTo V' ρ.toRingHom (AddMonoidHom.id _) L ∧
      (∃ b : ℂ, ‖b‖ = exp (u σ) ∧
        L (c₀ ^ Fintype.card n • V.vacElem) = b ^ Fintype.card n • V'.vacElem) ∧
      (∀ z : n → 𝔸f s.L,
        IsJetConjugateToPi ρ.toRingHom (places s.L ρ)
          (s.direction M B g σ₀) (s.direction M B g σ ∘ (places s.L ρ).symm)
          (V.finHeisenbergOp z V.vacElem) (L (V.finHeisenbergOp z V.vacElem))) ∧
      ∀ (k : Gf s.L n) (z : n → 𝔸f s.L),
        Arch.SectionBound
          (L (V.ϱ (finVec z) (V.ω (1,k) (c₀ ^ Fintype.card n • V.vacElem))))
          (Fintype.card n * u σ + (s.f * Fintype.card n : ℕ) * C)

set_option maxHeartbeats 1800000 in
theorem RankOne.moved_bound (h : s.RankOne M B g σ₀ c D) {y : ℕ} (hD : DecayRange a D y)
    (ρ : ℂ ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    s.MovedBound M B g σ₀ (c σ₀) (fun σ => log ‖c σ‖)
      (3 / 2 * log ((y : ℝ) + 2)) ρ n := by
  let σ := ρ.toRingHom.comp σ₀
  let V := stdSpace s.L n
  obtain ⟨T,ht,c',hc,hg⟩ := h.conjugate ρ
  let _ := T.weil s.units_for_tate
  let V' := stdSpace (Fibre s.L ρ) n
  obtain ⟨L,hs,hv,hj⟩ := T.transport s.units_for_tate (h.primitive σ₀) hg V V'
  have heq : ‖c'‖ = exp (log ‖c σ‖) := by
    rw [exp_log (norm_pos_iff.mpr (h.primitive σ))]
    exact hc
  refine ⟨T,L,hs,⟨c',heq,hv⟩,hj,fun k z => Arch.section_bound ?_ fun w => ?_⟩
  · have hn : c' ≠ 0 := norm_ne_zero_iff.mp (heq.trans_ne (exp_pos _).ne')
    exact Arch.moved_vacuum_ne (g := k) (g' := k) hs
      (fun _ h => h) (fun b hb => ⟨b,hb,rfl⟩) (fun _ h => h) (fun _ => rfl)
      hv (pow_ne_zero _ hn) z
  have hu : ‖c' ^ Fintype.card n‖ ≤ exp (log ‖c σ‖) ^ Fintype.card n := by
    rw [norm_pow,heq]
  have hh := Arch.moved_vacuum_bound (g := k) (g' := k) rfl hs
    (fun _ h => h) (fun b hb => ⟨b,hb,rfl⟩) (fun _ h => h) (fun _ => rfl)
    hv hu (stageRate_pos y) (conjugate_decay_fixed (s := s) T h.skew ht hD) z w
  refine hh.trans (exp_le_exp.mpr ?_)
  have he : s.f = Fintype.card (InfinitePlace (Fibre s.L ρ)) := Fintype.card_congr (places s.L ρ)
  rw [Arch.vacuum,← he]
  exact add_le_add le_rfl (fixed_packing_bound y (Nat.mul_pos
    (Fintype.card_pos (α := InfinitePlace s.L)) Fintype.card_pos))

/-- Uniform over all embeddings, all positive numbers of cells, all
moves, and all translates. The direct-image degree formula is absent. -/
theorem PrincipalFrames.uniform_moved_bound (a : ChosenBottom S ((ω.comp j).comp τ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock) [W : WeilData s.L]
      (σ₀ : B.L →+* ℂ) (h : B.Eigenchart) (P : s.PrincipalFrames M B g σ₀ h),
      W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F) →
      ∀ (ρ : ℂ ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
        s.MovedBound M B g σ₀ (P.coefficient σ₀) P.basisNorm C ρ n := by
  obtain ⟨U,hU⟩ := BottomFactor.finite_minimal a.F
  obtain ⟨y,hy⟩ := (decay_range (a := a) U).exists
  refine ⟨3 / 2 * log ((y : ℝ) + 2),mul_nonneg (by norm_num)
      (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])),?_⟩
  intro x s M B g W σ₀ h P hj ρ n _ _ _
  rw [show P.basisNorm = fun σ => log ‖P.coefficient σ‖ from funext P.basisNorm_eq]
  exact (P.rankOne hU hj).moved_bound hy ρ n

end Colmez.ChosenBottom.Stage
