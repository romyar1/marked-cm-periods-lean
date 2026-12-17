import ColmezArithmetic.GoodLocalThetaCell

/-!
# A rational displacement read on the extended Taylor point
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety Local.Ordinary MvPowerSeries CategoryTheory AlgebraicGeometry
  CommRingCat SeriesPoint Colmez.Vacuum NumberField

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {S : Type} [CommRing S] {A : Over (Spec (of S))} [AddObj A] {b : S →+* valRingCp p}
    (ξ : ℂ ≃+* ℂ_[p]) (P : Parameters I T p) (q : disc (ofHom b) T ⟶ A)
    (f : (I → ℂ) → ℂ) (V : MvPowerSeries I ℂ)

def ExtendedCell : Prop :=
  ∃ y : (I → ℂ) → (Spec (of ℂ) ⟶ (extended A (ofHom b)).left),
    TaylorPoint (transported ξ P.zero (extendDisc q)).left y ∧
    AnalyticCell y f (𝟙 (of (valRingCp p))) V

theorem ExtendedCell.read {U : MvPowerSeries I ℂ} (h : ExtendedCell ξ P q f V)
    (hq : Based q) (hf : Taylor U f) : ReadsCell ξ P (extendDisc q) U V := by
  obtain ⟨y,hy,hc⟩ := h
  exact hc.read (extendDisc_based hq) hy hf


end Colmez.Local.FrameReading
