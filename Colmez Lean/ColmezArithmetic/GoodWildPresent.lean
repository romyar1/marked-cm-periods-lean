import ColmezArithmetic.GoodWildLast
import ColmezArithmetic.GoodWildAxis
import ColmezArithmetic.GoodWildEquivariance

/-!
# Commuting multiplication laws from the smooth row chart
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary
open Tate.LeadingCoefficient

variable {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I T : Type} [Fintype I] [DecidableEq I]
    [Fintype T] {Q : Parameters I T p} {i : I} {s : Fin h}

/-- An integral self-map in the coordinates of a local factor. -/
def Preserves (A : Coord h d → MvPowerSeries I ℂ_[p]) (ha : ∀ x, (A x).constantCoeff = 0)
    (v : I → ℂ_[p]) : Prop :=
  ∀ x, rescale v (A x) ∈ SmoothChart.functions A ha

omit [Fintype I] [DecidableEq I] in
theorem Preserves.realize {D : Coord h d → MvPowerSeries I ℂ_[p]} {v : I → ℂ_[p]}
    {ha : ∀ x, (D x).constantCoeff = 0} (hv : Preserves D ha v) :
    ∃ P : Coord h d → MvPowerSeries (Coord h d) ℂ_[p],
      (∀ x, Integral (P x)) ∧ ∀ x, (P x).subst D = rescale v (D x) := by
  choose g hg using fun x => (SmoothChart.mem_iff D ha).mp (hv x)
  refine ⟨fun x => seriesToCp (g x),?_,hg⟩
  intro x m
  simpa [seriesToCp] using mem_valRingCp.mp (coeff m (g x)).property

/-- A smooth row chart with a Teichmüller action and a uniformizer
whose iterates give each row. No endomorphism coefficients or divisibility
conditions are specified. The spectrum gives the eigenvalues of the
uniformizer on the Lie factors belonging to each residue embedding. -/
structure RowChart (Q : Parameters I T p) (i : I) (ram : ℕ) (d : ℕ → ℕ) (s : Fin h)
    (D : Coord h d → MvPowerSeries I ℂ_[p]) (v u : I → ℂ_[p]) (ζ : ℂ_[p]) : Prop where
  ramification : 0 < ram
  chart : SplitCoordinates D
  smooth : ∀ x, D x ∈ Q.base.ring
  restricts : ∀ j, ∃ F : MvPowerSeries (Coord h d) ℂ_[p], Integral F ∧
    rescale (Pi.single i 1) (Q.u j) = rescale (Pi.single i 1) (F.subst D)
  unit_order : IsPrimitiveRoot ζ (p ^ h - 1)
  unit_value : u i = ζ ^ (p ^ s.val)
  unit_action : ∀ x, rescale u (D x) = C (rowAction d ζ x) * D x
  uniformizer : ‖v i‖ = (p : ℝ) ^ (-(1 / (ram : ℝ)))
  rows : IteratedRows D v
  eigenvalues : ∀ (t : Fin h) (ht : 0 < d t), ∃ α : Fin (d t) → ℂ_[p],
    (∀ j, ‖α j‖ = ‖v i‖) ∧ Spectrum D v t ht α
  integral_pi : Preserves D chart.origin v
  integral_p : Preserves D chart.origin (fun _ => (p : ℂ_[p]))

variable {D : Coord h d → MvPowerSeries I ℂ_[p]} {v u : I → ℂ_[p]} {ζ : ℂ_[p]}

theorem RowChart.axis (H : RowChart Q i ram d s D v u ζ) : WildAxis Q i ram d s := by
  obtain ⟨P,hP,hP'⟩ := H.integral_pi.realize
  obtain ⟨G,hG,hG'⟩ := H.integral_p.realize
  refine ⟨v i,P,G,D,v,?_,rfl,H.chart.origin,H.smooth,hP',hG',
    row_tangent H.unit_order H.unit_action H.unit_value,H.restricts⟩
  refine ⟨Fin.pos s,H.ramification,H.uniformizer,hP,H.chart.centered hP',
    (H.chart.equivariant H.unit_action hP').congruence (Fin.pos s) H.unit_order,
    H.rows.shift H.chart hP',?_,?_,hG,H.chart.centered hG',
    (H.chart.equivariant H.unit_action hG').congruence (Fin.pos s) H.unit_order,
    H.chart.scalar_tangent hG',H.chart.commute hP' hG'⟩
  · rintro ⟨t,n⟩ ⟨w,y⟩ hn hw
    have hwt : w = t := Fin.ext hw
    subst w
    obtain ⟨α,hα,hs⟩ := H.eigenvalues t (Fin.pos n)
    rw [H.rows.last H.chart hP' t n hn α hs y,norm_neg]
    have hb := (companion_norm (norm_nonneg _) (Tate.ScaledMulPi.norm_pi_le_one
      (Fact.out : p.Prime).two_le H.uniformizer) hα Finset.univ).2 y.val
    simpa only [Finset.card_univ,Fintype.card_fin] using hb
  · rintro ⟨t,n⟩ ⟨w,y⟩ hn hw hy
    have hwt : w = t := Fin.ext hw
    subst w
    obtain ⟨α,hα,hs⟩ := H.eigenvalues t (Fin.pos n)
    have hy' : y.val = 0 := hy
    change ‖coeff (Finsupp.single (⟨t,y⟩ : Coord h d) 1) (P ⟨t,n⟩)‖ = ‖v i‖ ^ (d t - y.val)
    rw [H.rows.last H.chart hP' t n hn α hs y,norm_neg,hy',Nat.sub_zero]
    have hb := (companion_norm (norm_nonneg _) (Tate.ScaledMulPi.norm_pi_le_one
      (Fact.out : p.Prime).two_le H.uniformizer) hα Finset.univ).1
    simpa only [Finset.card_univ,Fintype.card_fin] using hb

end Colmez.Local.Good
