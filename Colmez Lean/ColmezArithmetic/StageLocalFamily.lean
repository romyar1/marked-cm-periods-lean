import ColmezArithmetic.StageLocalValues
import ColmezArithmetic.LocalProductChain
import ColmezArithmetic.GoodPoincareData

/-!
# From finite support to the actual family of Schur matrices

Each generator contributes just one matrix entry. The finite support
at an edge supplies the common list of its translated vacua.
-/
noncomputable section
open New New.Space NumberField SharedLean SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal RankChain
attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (p : Nat.Primes) (η : ℂ ≃+* PadicAlgCl p.val)
    (t : InfinitePlace s.L → ℂ) (c : ℂ)

def jetFamily (r : ℕ) (hr : r < m x) (J : Type) [Fintype J]
    (u : J → Cells x r → 𝔸f s.L) : Local.Family (InfinitePlace s.L) p.val :=
  s.edgeFamily hx p r hr J (fun j => MvPowerSeries.map (complexToCp η)
    (Local.shiftSeries (fun i => s.auxiliaryScale hx l (s.branch hx l hc) i * t i) c (u j)))

set_option maxHeartbeats 850000 in
theorem realize_family (r : ℕ) (hr : r < m x) (J : Type) [Fintype J]
    (v : J → ℂ) (hv : ∀ j, v j ∈ s.localValues hx l hc p.val t c r) :
    ∃ u : J → Cells x r → 𝔸f s.L,
      (∀ j, u j ∈ localPeriods (Cells x r) p.val (s.localClear hx l hc)) ∧
      ∀ j, (s.jetFamily hx l hc p η t c r hr J u).Represents (η (v j)) := by
  unfold localValues Local.edgeValues at hv
  simp only [Set.mem_ofPred_eq] at hv
  choose u hu i j h using hv
  refine ⟨u,hu,fun k => ⟨1,fun _ => 1,fun _ => k,fun _ => i k,fun _ => j k,?_⟩⟩
  have hκ := (s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r + 1))
  rw [h k,Fintype.sum_unique]
  simp only [OneMemClass.coe_one,one_mul]
  exact map_schurJet hκ _ _ (complexToCp η) _

variable [IsGalois ℚ K] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (σ : B.L →+* ℂ) (D₀ : Budget a)

def CommonJets : Prop :=
  ∀ (r : ℕ) (hr : r < m x) (J : Type) [Fintype J] (u : J → Cells x r → 𝔸f s.L),
    (∀ j, u j ∈ localPeriods (Cells x r) p.val (s.localClear hx l hc)) →
    s.PoincareData M B p (η.toRingHom.comp σ) (Equiv.refl _)
      (s.jetFamily hx l hc p η t c r hr J u)

set_option maxHeartbeats 1050000 in
theorem poincare_of_product {z : ℂ}
    (hz : letI : PadicPlace p.val := ⟨complexToCp η⟩
          z ∈ productSpan (embValRing (p := p.val)).toSubring
            (s.localValues hx l hc p.val t c) (m x))
    (h : s.CommonJets hx l hc p η t c M B σ) :
    s.PoincareLocalExpansion M B p (η.toRingHom.comp σ) l D₀ (η z) := by
  have hs := Local.chain_of_product (p := p) η (s.stageWindow l D₀) (m x) rfl
    (s.localValues hx l hc p.val t c)
    (fun e L => s.LocalShape p e L ∧ s.PoincareData M B p (η.toRingHom.comp σ) e L) hz
  have hf : ∀ (i : Fin (m x)) (J : Type) [Fintype J] (v : J → ℂ),
      (∀ j, v j ∈ s.localValues hx l hc p.val t c i) →
      ∃ L : Local.Family (InfinitePlace s.L) p.val,
        (s.LocalShape p (Equiv.refl _) L ∧ s.PoincareData M B p (η.toRingHom.comp σ)
          (Equiv.refl _) L) ∧ ∀ j, L.Represents (η (v j)) := by
    intro i J _ v hv
    obtain ⟨u,hu,hj⟩ := s.realize_family hx l hc p η t c i i.isLt J v hv
    exact ⟨_,⟨s.edgeFamily_shape hx p i i.isLt J _,h i i.isLt J u hu⟩,hj⟩
  obtain ⟨d,e,he⟩ := hs hf
  exact ⟨d,e,fun i => (he i).1,fun i => (he i).2⟩

end Colmez.ChosenBottom.Stage
