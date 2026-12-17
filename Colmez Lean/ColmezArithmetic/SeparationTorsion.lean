import ColmezArithmetic.SeparationTower
import Lib.General.NumberTheory.StablyUnramified

/-!
# Roots of unity of the cyclotomic stages

Galois surjectivity over the tower identifies the torsion of F(ζₙ)
when n is even and captures the maximal abelian conductor of F.
We also record the automorphisms needed for the auxiliary prime norm.
-/

noncomputable section
open New NumberField IsCyclotomicExtension
open scoped Classical
namespace Colmez
variable {F L E : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Field E] [NumberField E] {n m : ℕ} [NeZero n] [NeZero m]

/-- No extra roots of unity occur in the stage field. -/
theorem torsion_pow_eq_one [Algebra F E] {ζ : E} (hz : IsPrimitiveRoot ζ n)
    (hg : Algebra.adjoin F {ζ} = ⊤) (hab : abelianConductor F ∣ n)
    (he : Even n) {y : E} (hy : IsOfFinOrder y) : y ^ n = 1 := by
  let : EmbeddedNumberField E := { toAlgebra := (Ω.fieldEmb E).toAlgebra }
  let ι := algebraMap E Ω
  have : NeZero (orderOf y) := ⟨(orderOf_pos_iff.mpr hy).ne'⟩
  let N := n * orderOf y
  have hd : n ∣ N := dvd_mul_right _ _
  have hpow : ι y ^ N = 1 := by
    rw [← map_pow, show N = orderOf y * n from mul_comm _ _, pow_mul, pow_orderOf_eq_one,
      one_pow, map_one]
  have hm : ι y ∈ cycloField n := by
    rintro ⟨g, hgn⟩
    let u := cyclotomicCharMod Ω N g
    have hu : ZMod.unitsMap hd u = 1 := by
      ext
      change ZMod.castHom hd (ZMod n) u.val = 1
      have h : u.val = (u.val.val : ZMod N) := (ZMod.natCast_zmod_val _).symm
      have h' := cyclotomicCharMod_eq_of_dvd (g := g) hd h
      rw [show cyclotomicCharMod Ω n g = 1 from hgn] at h'
      rw [h, map_natCast, ← h', Units.val_one]
    obtain ⟨σ, hσ⟩ := exists_gal_cyclotomicCharMod_eq_of_abelianConductor_dvd hab hz hg hd u hu
    have hfix : σ (ι y) = ι y := σ.commutes y
    change g (ι y) = ι y
    have h₁ : g (ι y) = ι y ^ u.val.val := smul_eq_pow_cyclotomicCharMod g hpow
    have h₂ : σ (ι y) = ι y ^ u.val.val := by
      have h : σ (ι y) = ι y ^ (cyclotomicCharMod Ω N σ).val.val :=
        smul_eq_pow_cyclotomicCharMod σ hpow
      rwa [hσ] at h
    exact h₁.trans (h₂.symm.trans hfix)
  have hp : IsPrimitiveRoot (⟨ι y, hm⟩ : cycloField n) (orderOf y) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp ((IsPrimitiveRoot.orderOf y).map_of_injective ι.injective)
  apply orderOf_dvd_iff_pow_eq_one.mp
  simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), he] using
    NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp

/-- Lift a unit modulo n that is trivial modulo m to an automorphism
of a normal overfield of L = F(ζₘ). -/
theorem cyclotomic_aut [Algebra F L] [Algebra L E] [Normal L E]
    {ξ : L} (hξ : IsPrimitiveRoot ξ m)
    (hg : Algebra.adjoin F {ξ} = ⊤) (hab : abelianConductor F ∣ m)
    (hd : m ∣ n) {a : ℕ} (ha : a.Coprime n) (he : a ≡ 1 [MOD m])
    {ζ : E} (hz : ζ ^ n = 1) : ∃ σ : Gal(E/L), σ ζ = ζ ^ a := by
  let ι := Ω.fieldEmb E
  let : Algebra E Ω := ι.toAlgebra
  let : EmbeddedNumberField L := { toAlgebra := (ι.comp (algebraMap L E)).toAlgebra }
  have : IsScalarTower L E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha
  have hu : ZMod.unitsMap hd u = 1 := by
    ext
    change ZMod.castHom hd (ZMod m) u.val = 1
    rw [show u.val = (a : ZMod n) from ZMod.coe_unitOfCoprime _ _, map_natCast]
    simpa using (ZMod.natCast_eq_natCast_iff a 1 m).mpr he
  obtain ⟨g, h⟩ := exists_gal_cyclotomicCharMod_eq_of_abelianConductor_dvd hab hξ hg hd u hu
  have hchar : (cyclotomicCharMod Ω n g).val = (a : ZMod n) := by
    rw [h]
    exact ZMod.coe_unitOfCoprime _ _
  refine ⟨g.restrictNormal E, (algebraMap E Ω).injective ?_⟩
  rw [AlgEquiv.restrictNormal_commutes, map_pow]
  exact cyclotomicCharMod_eq_iff.mp hchar _ (by rw [← map_pow, hz, map_one])

theorem RefinedBottom.stably_unramified {K F E : Type} [Field K] [CMType K]
    [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    {d : BottomData K F} (b : RefinedBottom d) (x : ℕ)
    [IsCyclotomicExtension {Scales.q b.Q x} F E] : StablyUnramified E := by
  have : NeZero (Scales.q b.Q x) := ⟨(Scales.q_pos b.Q_pos x).ne'⟩
  have hd : 5040 ∣ Scales.q b.Q x := d.factorial.trans (b.base_dvd.trans (dvd_mul_right _ _))
  obtain ⟨c, hc⟩ := hd
  have hz := (zeta_spec (Scales.q b.Q x) F E).pow (NeZero.pos _) (hc.trans (mul_comm _ _))
  have : HasPrimitiveRoot5040 E := ⟨⟨_, hz⟩⟩
  infer_instance

end Colmez
