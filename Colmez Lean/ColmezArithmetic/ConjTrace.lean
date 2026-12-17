/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodPairing.lean, lines 141–247,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjPairing

/-!
# Recovering the trace polarizer from the adelic character
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open New.stdLattice Complex
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1700000
variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}
variable [WeilData E] {ι : K →+* ℂ}

/-- The finite adelic coefficient of the conjugate alternating form in the
rational coordinates of the period ideal. -/
def finitePolarizer (T : IdealPeriods M E η ρ) : 𝔸f E :=
  finAdeleIncl ℚ E (ERH.IntrinsicWeil.cyclotomicUnit ρ).val.val *
    (algebraMap E (𝔸f E) (WeilData.j : E) * (WeilData.α : (𝔸f E)ˣ).val * star (WeilData.α : (𝔸f E)ˣ).val) *
    (T.idele.inv * star T.idele.inv)

private theorem rationalPhase (T : IdealPeriods M E η ρ)
    (B : RealComplexForm (InfinitePlace E → ℂ))
    (read : ∀ (n : ℕ) (hn : n ≠ 0) (a b : E) (ha : T.idele.inv * algebraMap E _ a ∈ Ô E)
        (hb : T.idele.inv * algebraMap E _ b ∈ Ô E),
        (Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) / n) : ℂ) =
          ρ (markedDivisionPair E n hn (T.numerator b hb) (T.numerator a ha))) (a b : E) :
    Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b))) =
      ψf E (T.finitePolarizer * algebraMap E (𝔸f E) (star b * a)) := by
  let f := algebraMap E (𝔸f E)
  let g (x : E) := T.idele.inv * f x
  obtain ⟨d,hd,h⟩ := exists_forall_mul_mem_Ô ![g a,g b]
  have clear (x : E) (hx : (d : 𝔸f E) * g x ∈ Ô E) :
      T.idele.inv * f ((d : E) * x) ∈ Ô E := by
    simpa only [map_mul,map_natCast,mul_left_comm, g] using hx
  let ha := clear a (h 0)
  let hb := clear b (h 1)
  let m := d*d
  have hm : m ≠ 0 := mul_ne_zero hd hd
  let u := (isUnit_natCast_finAdele (E := E) hm).unit
  have eqn := read m hm _ _ ha hb
  have axis (x : E) : T.periodVector (fun _ ↦ (d : E)*x) = d • T.periodVector (fun _ ↦ x) := by
    rw [← map_nsmul]
    congr 1
    funext i
    simp
  rw [axis,axis] at eqn
  have cancel (x y : InfinitePlace E → ℂ) : B.riemannForm (d • x) (d • y) / (m : ℝ) = B.riemannForm x y := by
    simp only [map_nsmul, LinearMap.smul_apply]
    simp [m, nsmul_eq_mul, field]
  rw [cancel] at eqn
  apply Circle.ext
  refine eqn.trans ?_
  change ρ (ψf E (_ * (u.inv * star (T.numerator _ hb).val * (T.numerator _ ha).val))) = _
  rw [ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit]
  apply congrArg (fun x : 𝔸f E ↦ (ψf E x : ℂ))
  have inv : u.inv * ((d : 𝔸f E) * d) = 1 := by
    rw [← Nat.cast_mul]
    exact u.inv_val
  calc
    _ = (T.finitePolarizer * f (star b * a)) * (u.inv * ((d : 𝔸f E) * d)) := by
      simp only [numerator, finitePolarizer, f, map_mul, map_natCast, star_mul', star_natCast,
        ← star_algebraMap_finAdele]
      ring
    _ = _ := by rw [inv, mul_one]

/-- A real additive functional on a number field whose character agrees with a
single finite adelic multiplier is a trace against a global field element. -/
theorem exists_trace_of_finite_character {E : Type} [Field E] [NumberField E]
    (f : E →+ ℝ) (δ : 𝔸f E)
    (pairing : ∀ a : E, Real.fourierChar (f a) = ψf E (algebraMap E (𝔸f E) a * δ)) :
    ∃ j : E, algebraMap E (𝔸f E) j = δ ∧ ∀ a, (Algebra.trace ℚ E (j * a) : ℝ) = f a := by
  have rat (a : E) : ∃ q : ℚ, (q : ℝ) = f a := by
    obtain ⟨q,hq⟩ := exists_ψf_eq_fourierChar (algebraMap E (𝔸f E) a * δ)
    have e : Real.fourierChar (f a - q) = 1 := by rw [AddChar.map_sub_eq_div, pairing, hq, div_self']
    obtain ⟨n,hn⟩ := fourierChar_eq_one_iff.mp e
    exact ⟨n + q, mod_cast (eq_add_of_sub_eq hn).symm⟩
  choose v hv using rat
  let g : E →+ ℚ := AddMonoidHom.mk' v (by intro a b; exact_mod_cast
    (show ((v (a+b) : ℚ) : ℝ) = (v a : ℝ) + v b by rw [hv,hv,hv,map_add]))
  obtain ⟨j,hj⟩ := ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).surjective g.toRatLinearMap
  have trace (a : E) : Algebra.trace ℚ E (j * a) = v a := by
    simpa [LinearMap.BilinForm.toDual_def,g] using LinearMap.congr_fun hj a
  refine ⟨j,eq_of_forall_ψf_mul_eq (denseRange_algebraMap_finAdele.eq fun a ↦ ?_),fun a ↦ (trace a) ▸ hv a⟩
  rw [← map_mul, ψf_coe, mul_comm a j, trace, hv, pairing]

/-- The conjugate fibre itself supplies the global trace polarizer. Its finite
image and every rational value of its alternating form are determined by the
action of the specified automorphism on all divisions. -/
theorem exists_tracePolarizer (T : IdealPeriods M E η ρ)
    (par : M.line.picClass.ParallelogramLaw) (hη : ρ.toRingHom.comp ι = η)
    {C : GeometricFibreChart ι M E} (cal : T.Calibrated C) :
    let L := M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
    let t := atGeneric (O := ℂ) T.uniformisation.expMap
    ∃ (j : E) (B : RealComplexForm (InfinitePlace E → ℂ)) (χ : (InfinitePlace E → ℂ) → ℂ) (F : AnalyticPowerFrame L t 1),
      algebraMap E (𝔸f E) j = T.finitePolarizer ∧ IsAppellHumbert (L := T.uniformisation.lattice) B χ ∧
      (∀ l ∈ T.uniformisation.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ a b : E, B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) =
        (Algebra.trace ℚ E (j * star b * a) : ℝ) := by
  intro L t
  obtain ⟨B,χ,F,data,shift,read⟩ := T.exists_polarization par hη cal
  let A := algebraMap E (𝔸f E)
  let R (b : E) : E →+ ℝ := AddMonoidHom.mk' (fun a ↦
    B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b))) (by
      intro a c
      rw [show (fun _ : Unit ↦ a + c) = (fun _ ↦ a) + (fun _ ↦ c) from rfl, map_add,map_add]
      rfl)
  have dual (b : E) := exists_trace_of_finite_character (R b) (T.finitePolarizer * A (star b)) (by
    intro a
    have h := T.rationalPhase B read a b
    exact h.trans (congrArg (ψf E) (by dsimp only [A]; rw [map_mul (algebraMap E (𝔸f E))]; ring)))
  obtain ⟨j,hj,_⟩ := dual 1
  rw [star_one,map_one,mul_one] at hj
  refine ⟨j,B,χ,F,hj,data,shift,?_⟩
  intro a b
  obtain ⟨c,hc,tr⟩ := dual b
  have eqc : j * star b = c := (algebraMap E (𝔸f E)).injective (by rw [map_mul,hj, hc])
  exact (eqc ▸ tr a).symm

end Colmez.Vacuum.IdealPeriods
