/-
The quadratic correction in metric_of_riemann adapts Axiom Math,
Lib/Shimura/ComplexTheta/AppellHumbertData.lean, lines 365–396
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
Here it changes the actual analytic frame on the integral line.
-/
import ColmezArithmetic.SeparationSignMetric

/-!
# Recovering the form from all torsion pairings

On a pair of periods, the phases at their N-division points determine
the alternating form modulo N for every N. Full rank then determines
it on the covering space. A holomorphic quadratic change of frame
removes the symmetric part of an Appell–Humbert presentation.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical Real
namespace Colmez.Vacuum.WeilComparison
variable {V : Type} [FinComplexSpace V] (Λ : Submodule ℤ V) [IsFullRankLattice Λ]
    {B D : RealComplexForm V}

private theorem exact_of_phases {x y : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → Real.fourierChar ((n : ℝ)⁻¹ * x) = Real.fourierChar ((n : ℝ)⁻¹ * y)) :
    x = y := by
  obtain ⟨n,hn⟩ := exists_nat_gt |x-y|
  have hn' : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg _) hn
  have hn₀ : n ≠ 0 := by exact_mod_cast hn'.ne'
  have H : Real.fourierChar ((n : ℝ)⁻¹ * (x-y)) = 1 := by
    rw [mul_sub,AddChar.map_sub_eq_div,h n hn₀,div_eq_one]
  obtain ⟨k,hk⟩ := fourierChar_eq_one_iff.mp H
  have hk' : |(k : ℝ)| < 1 := by
    rw [← hk,← div_eq_inv_mul,abs_div,abs_of_pos hn',div_lt_one hn']
    exact hn
  have hk₀ : |k| < 1 := by exact_mod_cast hk'
  have hz : k = 0 := by rw [abs_lt] at hk₀; omega
  rw [hz,Int.cast_zero] at hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (inv_ne_zero hn'.ne'))

theorem riemann_of_phases (h : ∀ (N : ℕ), N ≠ 0 → ∀ x y : V, N • x ∈ Λ → N • y ∈ Λ →
    B.riemannPhase (N • x) y = D.riemannPhase (N • x) y) :
    B.riemannForm = D.riemannForm := by
  have span := IsZLattice.span_top (K := ℝ) (L := Λ)
  refine LinearMap.ext_on span fun x hx => LinearMap.ext_on span fun y hy => ?_
  refine exact_of_phases fun N hN => ?_
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have eq (z : V) : N • ((N : ℝ)⁻¹ • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn]
  have e := h N hN ((N : ℝ)⁻¹ • x) ((N : ℝ)⁻¹ • y) (by rwa [eq]) (by rwa [eq])
  rw [eq,RealComplexForm.riemannPhase,RealComplexForm.riemannPhase,map_smul (B.riemannForm x),
    map_smul (D.riemannForm x),smul_eq_mul,smul_eq_mul] at e
  exact Circle.ext e

variable {X : Scheme.{0}} {I : Type} {L : LineBundle X I}
    {p : V → (Spec (of ℂ) ⟶ X)} (F : AnalyticFrame p L) {χ ψ : V → ℂ}

omit [IsFullRankLattice Λ] in
set_option maxHeartbeats 1050000 in
theorem metric_of_riemann (hB : IsAppellHumbert (L := Λ) B χ)
    (hD : IsAppellHumbert (L := Λ) D ψ) (h : B.riemannForm = D.riemannForm)
    (ha : F.Multiplier Λ B χ) : ∃ G : AnalyticFrame p L, G.Metric Λ D := by
  have hs (u v : V) : D u v - B u v = D v u - B v u := by
    have e := hB.sub_eq_riemannForm u v
    rw [h] at e
    linear_combination hD.sub_eq_riemannForm u v - e
  let q (z : V) := (D z z - B z z) / 2
  have hlin (c : ℂ) (u : V) : (D-B) (c • u) = c • (D-B) u := by
    ext v
    change D (c • u) v - B (c • u) v = c • (D u v - B u v)
    rw [hs,hs u v,map_smul,map_smul,smul_sub]
  let T : V →L[ℂ] V →L[ℂ] ℂ := { D-B with map_smul' := hlin }
  have hq (z : V) : AnalyticAt ℂ q z := by
    change AnalyticAt ℂ (fun v => T v v / 2) z
    let Δ := (ContinuousLinearMap.id ℂ V).prod (ContinuousLinearMap.id ℂ V)
    have hq' : AnalyticAt ℂ (fun v => T v v) z :=
      (T.analyticAt_bilinear (Δ z)).comp (Δ.analyticAt z)
    exact hq'.div analyticAt_const (by norm_num)
  let G : AnalyticFrame p L := {
    value := fun z i => Complex.exp (q z) * F.value z i
    nonzero := fun z i hi => mul_ne_zero (Complex.exp_ne_zero _) (F.nonzero z i hi)
    analytic := fun z i hi => (hq z).cexp.mul (F.analytic z i hi)
    transition := fun z i j hi hj => by rw [mul_assoc,F.transition _ _ _ hi hj] }
  refine ⟨G,?_⟩
  intro l hl z i hi
  have he : q (z+l) + (B l z + B l l / 2) = (D l z + D l l / 2) + q z := by
    simp only [q,map_add,_root_.add_apply]
    linear_combination hs z l / 2
  change ‖Complex.exp (q (z+l)) * F.value (z+l) i‖ =
    _ * ‖Complex.exp (q z) * F.value z i‖
  rw [ha _ hl _ _ hi,show Complex.exp (q (z+l)) * (χ l * Complex.exp (B l z + B l l / 2) *
    F.value z i) = χ l * (Complex.exp (q (z+l)) * Complex.exp (B l z + B l l / 2)) *
    F.value z i by ring,← Complex.exp_add,he,Complex.exp_add]
  simp only [norm_mul,hB.norm_eq_one l hl,one_mul,mul_assoc]

end Colmez.Vacuum.WeilComparison
