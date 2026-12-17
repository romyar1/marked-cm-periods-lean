import ColmezArithmetic.SeparationAuxTransport

/-!
# The actual Schur inequality on a single class summand

An individual external translate is a datum of the finite Weil
representation. Its coefficient is one. Each matrix of a class tuple
acts through the actual theta kernel and the transport is independent
of both the class tuple and the displacement.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A : CMModel (ω.comp j) S) (D : Budget a) (v : (B.L →+* ℂ) → ℝ)

/-- One external displacement of a primitive product vacuum. -/
def vacuumDatum {r : ℕ} (c₀ : ℂ) (δ : Cells x r → 𝔸f s.L) : (s.arrowSpace r).finitePart :=
  ⟨(s.arrowSpace r).finHeisenbergOp δ (c₀ • (s.arrowSpace r).vacElem),
    finHeisenbergOp_mem_finitePart δ ((s.arrowSpace r).finitePart.smul_mem c₀
      (s.arrowSpace r).vacElem_mem_finitePart)⟩

/-- The next Weyl vector at fixed classes, before summing any class or
any external coefficient. -/
def advance (σ₀ : B.L →+* ℂ) (r : ℕ) (hr : r < m x) (c₀ : ℂ)
    (δ : Cells x r → 𝔸f s.L) (y : Gf s.L (Rows x r)) (y' : Gf s.L (Rows x (r + 1)))
    (ξ : s.Input hx r → ℂ) : s.Input hx (r + 1) → ℂ :=
  let k := s.upperKernel hx l d b₀ u r hr (s.direction M B g σ₀)
  k.jetMap (k.ω (y, y') (s.vacuumDatum c₀ δ)) ξ

set_option maxHeartbeats 1000000 in
theorem advance_bound {σ₀ σ : B.L →+* ℂ} {ρ : ℂ ≃+* ℂ} {r : ℕ} (hr : r < m x)
    {c₀ : ℂ} (J : s.JetTransport M B g σ₀ σ ρ r c₀ (v σ))
    (δ : Cells x r → 𝔸f s.L) (y : Gf s.L (Rows x r)) (y' : Gf s.L (Rows x (r + 1)))
    (ξ : s.Input hx r → ℂ) :
    √(weylNormSq (ρ ∘ s.advance hx l d b₀ u M B g σ₀ r hr c₀ δ y y' ξ)) ≤
      exp (s.edgeCost hx l M B g A D v σ r / 2) * √(weylNormSq (ρ ∘ ξ)) := by
  let p := Finsupp.single δ (1 : ℂ)
  have hp : (∑ z ∈ p.support, ‖ρ (p z)‖) ≤ exp (0 / 2) := by simp [p]
  have hsum : (∑ z ∈ p.support, p z • (s.arrowSpace r).finHeisenbergOp z
      (c₀ • (s.arrowSpace r).vacElem)) = (s.vacuumDatum c₀ δ).val := by
    simp [p, vacuumDatum]
  have ha := s.arrow_source hx u r
  have hb := s.arrow_target hx u r
  have hκ := (s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r + 1))
  let H : ℕ+ := ⟨(s.diagram hx).a + (s.diagram hx).extra (Fintype.card (Rows x (r + 1))) + 1,
    Nat.succ_pos _⟩
  have hM : (0 : ℝ) < ((l.p₀ * l.p₁ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos l.first.prime.pos l.second.prime.pos)
  have hs (i : InfinitePlace s.L) : (s.direction M B g σ ∘ J.e.symm) (J.e i) ≠ 0 := by
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact s.direction_ne M B g σ i
  have he := Arch.schur_edge_bound (χ := s.arrowChar u r (Rows x r))
    (χ' := s.arrowChar u r (Rows x (r + 1))) (σ := ρ)
    (Arch.conjugation_of_translates J.scales J.jets)
    J.lattice J.onto J.reflects J.move J.action J.primitive J.norm.le (Vacuum.stageRate_pos x) J.decay
    p hp y y' H hκ hM (s.scale_norm hx l b₀ ρ) hs ξ
  have hc : Fintype.card (InfinitePlace J.T) * Fintype.card (Cells x r) =
      Fintype.card (InfinitePlace s.L × Cells x r) := by
    rw [← Fintype.card_congr J.e]
    symm
    rw [Fintype.card_prod]
  rw [hsum, hc] at he
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
  exact he

end Colmez.ChosenBottom.Stage
