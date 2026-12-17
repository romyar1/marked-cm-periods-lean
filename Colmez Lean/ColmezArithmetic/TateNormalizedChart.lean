import ColmezArithmetic.TateSignedFrame
import ColmezArithmetic.TateDivisionTransfer
import ColmezArithmetic.TateCommonScale
import ColmezArithmetic.TateAxisPhase

/-!
# Division points in a normalized conjugate chart

Choose the rational scale using the common polarizer ratio. The
cyclotomic unit and the finite frame are still those of this particular
lift to the complex numbers.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E F : Type} [Field K] [Field E] [CMType E] [W : WeilData E]
    [Field F] [CMType F] [Algebra F E] {η : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} (ρ : ℂ ≃+* ℂ)
    [W' : WeilData (Fibre E ρ)] [ModuleObj (𝓞 E) M.group]
    (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (ρ.toRingHom.comp η) M (Fibre E ρ))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    (law : M.line.picClass.ParallelogramLaw)
    {t : E} (b : ChartScale F E t) (ht : W.j / (show E from W'.j) = t)
    (hu : UnitCertificate E)

include hC hD law ht hu in
set_option maxHeartbeats 1600000 in
theorem normalized_generator :
    ∃ T : Tate E ρ, T.t = algebraMap F E b.p.t ∧
      (show E from (T.weil hu).j) * (b.q * star b.q) = (show E from W'.j) ∧
      ∀ (N : ℕ) (hN : N ≠ 0),
        (markedExpMap (M := M) (σ := ρ.toRingHom.comp η) D.uniformization
          (rationalImage W' ((show Fibre E ρ from b.q⁻¹) • divisionLift (T.weil hu) hN))).left =
        specMap ρ.toRingHom ≫ (markedExpMap (M := M) (σ := η) C.uniformization
          (halfPoint N (divisionGenerator E hN))).left := by
  let R := signedTate ρ C D hC hD law
  let T := b.transport R ht
  refine ⟨T,b.norm,?_,?_⟩
  · change W.j / (b.q * star b.q * t) * (b.q * star b.q) = (show E from W'.j)
    have e := b.ne
    have hj := W.j_ne_zero
    have hj' : (show E from W'.j) ≠ 0 := W'.j_ne_zero
    have eq : ∀ (x y : E), x ≠ 0 → y ≠ 0 →
        W.j / (x * star x * (W.j / y)) * (x * star x) = y := by
      intro x y hx hy
      have hs := star_ne_zero.mpr hx
      field_simp
    exact (congrArg (fun z => W.j / (b.q * star b.q * z) * (b.q * star b.q)) ht.symm).trans
      (eq b.q _ e hj')
  · intro N hN
    apply conjugate_generator C ρ D hC hD (T.weil hu) b.ne _ hN
    let a := signedUnit ρ C D hC hD
    let β : (𝔸f E)ˣ := W'.α
    change T.u.val * W.α.val = algebraMap E (𝔸f E) b.q * β.val * a.val.val
    rw [show T.u.val = algebraMap E (𝔸f E) b.q * R.u.val from rfl]
    change algebraMap E (𝔸f E) b.q * (β.val * a.val.val * W.α.inv) * W.α.val = _
    rw [mul_assoc _ (_ * W.α.inv) W.α.val,mul_assoc _ W.α.inv W.α.val,
      W.α.inv_val,mul_one,mul_assoc]

end Colmez.Vacuum
