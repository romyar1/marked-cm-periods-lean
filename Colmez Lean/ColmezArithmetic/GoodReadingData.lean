import ColmezArithmetic.GoodPoincareData
import ColmezArithmetic.GoodReadingField
import ColmezArithmetic.GoodReadingMatrix
import ColmezArithmetic.GoodReadingPolarization

/-!
# Nonterminal theta data from complex readings of algebraic frames
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

open Local.FrameReading

/-- Normalize the algebraic line comparisons on the complex formal
point transported from the universal point of the model. The same
comparison of fields and the same Hermitian frame are used for
every translated cell of the family. -/
def ReadingData : Prop :=
  ∃ (ξ : ℂ ≃+* ℂ_[p.val]) (U : MvPowerSeries I ℂ),
    let P := s.modelParameters M B p ι e
    let t := (B.C.integralOrigin p ι).affine.universal
    ReadsPolarization ξ P t U (s.integerAction M B p ι e)
      (fun z i => s.dualValueAt M B p ι (e i) z)
      (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)) ∧
    ∀ j, ReadsMatrix ξ P t U (L.F j)

omit [IsGalois ℚ K] in
theorem poincareData_of_reading (h : s.ReadingData M B p ι e L) :
    s.PoincareData M B p ι e L := by
  obtain ⟨ξ,U,h⟩ := h
  refine ⟨MvPowerSeries.map ξ.toRingHom U,?_,fun j => (h.2 j).smooth⟩
  exact ⟨by rw [constantCoeff_map,h.1.origin,map_one],h.1.cube_ratio,h.1.rosati_ratio,
    h.1.graph_ratio⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def ReadingLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.ReadingData M B p ι e (d.L r))

theorem poincareLocalExpansion_of_reading
    (h : s.ReadingLocalExpansion M B p ι l D₀ z) :
    s.PoincareLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.poincareData_of_reading M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def ReadingRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.ReadingLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem poincareRepresentatives_of_reading
    (h : s.ReadingRepresentatives M B l D₀ T₀ V σ₀) :
    s.PoincareRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.poincareLocalExpansion_of_reading M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
