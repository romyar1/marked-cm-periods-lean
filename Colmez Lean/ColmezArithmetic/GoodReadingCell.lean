import ColmezArithmetic.GoodReadingMatrix
import ColmezArithmetic.GoodReadingRegular
import ColmezArithmetic.GoodReadingOpens

/-!
# Clearing a displacement on the actual analytic germ of the model
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint Good Filter Colmez.Vacuum
open scoped Topology

variable {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    {p : ℕ} [Fact p.Prime] {B : CommRingCat} {A : Over (Spec B)} [AddObj A]
    {b : B ⟶ of (valRingCp p)} (ξ : ℂ ≃+* ℂ_[p]) (P : Parameters I T p)
    (t : disc b T ⟶ A) (x : (I → ℂ) → (Spec (of ℂ) ⟶ A.left))
    (f : (I → ℂ) → ℂ)

/-- An analytic cell after clearing a displacement of order prime to p.
The identity is a germ on the complex Lie space. The local trivialization
is required to contain the origin on the integral model. -/
def AnalyticCell (b : B ⟶ of (valRingCp p)) (V : MvPowerSeries I ℂ) : Prop :=
  ∃ (d : ℕ) (J : Type) (L : LineBundle A.left J) (s : J → PointFn A.left) (j : J)
    (k : (I → ℂ) → ℂ), p.Coprime d ∧ L.IsSection s ∧
    LandsIn (0 : Over.mk (Spec.map b) ⟶ A).left (L.opens j) ∧ Taylor V k ∧
    ∀ᶠ w in 𝓝 0, k ((d : ℂ) • w) = f w ^ (d^2) * s j (of ℂ) (x w)

def AnalyticMatrix (b : B ⟶ of (valRingCp p)) (G : MvPowerSeries (I × m × n) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries I ℂ) (w : Fin k → valRingCp p),
    G = ∑ j, C (w j : ℂ_[p]) * ∏ c, injectCell c (MvPowerSeries.map ξ.toRingHom (V j c)) ∧
    ∀ j c, AnalyticCell x f b (V j c)

variable {ξ P t x f} {U V : MvPowerSeries I ℂ}

theorem Taylor.power (h : Taylor U f) (n : ℕ) : Taylor (U^n) (fun w => f w ^ n) := by
  refine ⟨fun v => (h.analytic v).pow n,fun v => ?_⟩
  rw [map_pow,h.along]
  exact (taylorAtZero_pow (h.analytic v) n).symm

theorem AnalyticCell.read (h : AnalyticCell x f b V)
    (ht : Based t) (hq : TaylorPoint (transported ξ P.zero t).left x)
    (hf : Taylor U f) : ReadsCell ξ P t U V := by
  obtain ⟨d,J,L,s,j,k,hd,hs,h₀,hk,he⟩ := h
  have hy := in_open ht h₀
  have hm : LandsIn (transported ξ P.zero t).left (L.opens j) :=
    hy.comp (changeToComplex b ξ P.zero).left
  have hx : LandsIn (x 0) (L.opens j) := by
    have ha := (hq.along 0).at_zero
    rw [zero_smul] at ha
    rw [← ha]
    exact (hm.comp _).comp _
  have hg := hq.regular (hs.1 j) hx hm
  refine ⟨d,_,hd,⟨J,L,s,j,hs,hy,rfl⟩,?_⟩
  apply (hk.scale _).eq_of_germ ((hf.power _).mul hg)
  intro v
  have htend : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => z • v) 0 := by fun_prop
    simpa only [zero_smul] using! hc.tendsto
  exact htend.eventually he

theorem AnalyticMatrix.read {G : MvPowerSeries (I × m × n) ℂ_[p]}
    (h : AnalyticMatrix ξ x f b G) (ht : Based t)
    (hq : TaylorPoint (transported ξ P.zero t).left x) (hf : Taylor U f) :
    ReadsMatrix ξ P t U G := by
  obtain ⟨k,V,w,hG,hv⟩ := h
  exact ⟨k,V,w,hG,fun j c => (hv j c).read ht hq hf⟩

end Colmez.Local.FrameReading
