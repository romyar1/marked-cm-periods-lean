import ColmezArithmetic.GoodReadingLine
import ColmezArithmetic.GoodReadingMap
import ColmezArithmetic.GoodUnscaled

/-!
# Translated matrix germs read on the integral abelian scheme
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint Good

variable {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    {p : ℕ} [Fact p.Prime] {B : CommRingCat} {A : Over (Spec B)}
    {b : B ⟶ of (valRingCp p)} (ξ : ℂ ≃+* ℂ_[p]) (P : Parameters I T p)
    (t : disc b T ⟶ A) (U : MvPowerSeries I ℂ)

/-- After clearing a displacement, a cell is the Hermitian frame
to the prescribed power times the value of an algebraic section. -/
def ReadsCell (V : MvPowerSeries I ℂ) : Prop :=
  ∃ (d : ℕ) (W : MvPowerSeries I ℂ), p.Coprime d ∧ ReadsSection ξ P.zero t W ∧
    rescale (fun _ => (d : ℂ)) V = U ^ (d^2) * W

def ReadsMatrix (G : MvPowerSeries (I × m × n) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries I ℂ) (w : Fin k → valRingCp p),
    G = ∑ j, C (w j : ℂ_[p]) * ∏ c, injectCell c (MvPowerSeries.map ξ.toRingHom (V j c)) ∧
    ∀ j c, ReadsCell ξ P t U (V j c)

variable {ξ P t U}

omit [Fintype I] in
theorem ReadsCell.smooth {V : MvPowerSeries I ℂ} (h : ReadsCell ξ P t U V) :
    SmoothDisplacement P (MvPowerSeries.map ξ.toRingHom U) (MvPowerSeries.map ξ.toRingHom V) := by
  obtain ⟨d,W,hd,hw,he⟩ := h
  refine ⟨d,_,hd,hw.smooth,?_⟩
  have hh := congrArg (MvPowerSeries.map ξ.toRingHom) he
  have hc : scalars ξ.toRingHom (fun _ : I => (d : ℂ)) = fun _ => (d : ℂ_[p]) := by
    funext i
    exact map_natCast ξ.toRingHom d
  rwa [map_rescale,hc,map_mul,map_pow] at hh

omit [Fintype I] in
theorem ReadsMatrix.smooth {G : MvPowerSeries (I × m × n) ℂ_[p]} (h : ReadsMatrix ξ P t U G) :
    SmoothMatrix P (MvPowerSeries.map ξ.toRingHom U) G := by
  obtain ⟨k,V,w,he,hv⟩ := h
  exact ⟨k,fun j c => MvPowerSeries.map ξ.toRingHom (V j c),w,he,
    fun j c => (hv j c).smooth⟩

end Colmez.Local.FrameReading
