/-
The closed-fibre coefficient argument is adapted from Axiom Math,
New/Derivatives/Vacuum/PrincipalThetaModel.lean, lines 77–131 and 245–255
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-!
# Vanishing on the geometric fibre puts all coefficients in its prime
-/

noncomputable section
namespace Colmez.Vacuum

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-- A coefficient killed after a field extension of the closed base belongs to the
extended prime ideal in every affine test algebra, including nonreduced algebras. -/
private theorem mem_extended_kernel {R F : Type} [CommRing R] [Field F] (ρ : R →+* F)
    [hmax : (RingHom.ker ρ).IsMaximal] (B : CommRingCat.{0}) (b : R →+* B) (v : B)
    (hv : ∀ (C : CommRingCat.{0}) (f : B →+* C) (g : F →+* C), f.comp b = g.comp ρ → f v = 0) :
    v ∈ (RingHom.ker ρ).map b := by
  let m := RingHom.ker ρ
  let k := R ⧸ m
  let := Ideal.Quotient.field m
  let J := m.map b
  let A := B ⧸ J
  let kA : k →+* A := Ideal.quotientMap J b (Ideal.le_comap_map)
  let kF : k →+* F := Ideal.Quotient.lift m ρ (fun _ h ↦ h)
  let := kA.toAlgebra
  let := kF.toAlgebra
  let C := TensorProduct k A F
  let u : A →+* C := (Algebra.TensorProduct.includeLeft : A →ₐ[k] C).toRingHom
  let w : F →+* C := (Algebra.TensorProduct.includeRight : F →ₐ[k] C).toRingHom
  have agree : (u.comp (Ideal.Quotient.mk J)).comp b = w.comp ρ := by
    ext r
    change u (algebraMap k A (Ideal.Quotient.mk m r)) = w (algebraMap k F (Ideal.Quotient.mk m r))
    simp only [u, w, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have hi : Function.Injective u := Algebra.TensorProduct.includeLeft_injective (S := k) kF.injective
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi ((hv (.of C) _ w agree).trans (map_zero u).symm))

variable {K : Type} [Field K]

abbrev closedMap (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    𝓞 K →+* IsLocalRing.ResidueField (embValRing (p := p)) :=
  (Spec.preimage (residueBase σ p)).hom

theorem coeff_mem_of_reduced_zero (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] [hmax : (RingHom.ker (closedMap σ p)).IsMaximal]
    (s : M.line.H0 (𝓞 K))
    (hz : reducedPowerSection (M := M) (σ := σ) (p := p) (N := 1) s.property.1 = 0)
    (i : M.chart) (B : CommRingCat.{0}) (x : Spec B ⟶ M.group.left) (hx : LandsIn x (M.line.opens i)) :
    s.val i B x ∈ (RingHom.ker (closedMap σ p)).map (Spec.preimage (x ≫ M.group.hom)).hom := by
  classical
  apply mem_extended_kernel
  intro C f g hfg
  let u := Spec.map (CommRingCat.ofHom f) ≫ x
  have hu : u ≫ M.group.hom = specMap g ≫ residueBase σ p := by
    rw [← Spec.map_preimage (residueBase σ p)]
    change (specMap f ≫ x) ≫ _ = _
    rw [Category.assoc, ← Spec.map_preimage (x ≫ M.group.hom), ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun h ↦ specMap h) hfg
  let t := pullback.lift u (specMap g) hu
  have he : t ≫ fibreMap σ M p = u := pullback.lift_fst ..
  have hi : LandsIn t ((fibrePower σ M p 1).opens (fun _ ↦ i)) := by
    apply (landsIn_iInf _).mpr
    intro _
    apply landsIn_preimage.mpr
    change LandsIn (t ≫ fibreMap σ M p) _
    rw [he]
    exact hx.comp _
  have h := congrArg (fun v : (fibrePower σ M p 1).H0 _ ↦ v.val (fun _ ↦ i) C t) hz
  change (if LandsIn t ((fibrePower σ M p 1).opens (fun _ ↦ i)) then
    ∏ _ : Fin 1, s.val i C (t ≫ fibreMap σ M p) else 0) = 0 at h
  rw [ite_eq_left hi, Fin.prod_univ_one, he, show u = Spec.map (CommRingCat.ofHom f) ≫ x from rfl, s.property.1.1 i _ x hx] at h
  exact h

theorem closedMap_ker_ne_bot [NumberField K] (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    RingHom.ker (closedMap σ p) ≠ ⊥ := by
  let ρ := closedMap σ p
  let m := RingHom.ker ρ
  have hp : (p : 𝓞 K) ∈ m := by
    change (Spec.preimage (specMap (IsLocalRing.residue (embValRing (p := p))) ≫ integralBase σ p)).hom p = 0
    rw [Spec.preimage_comp, Spec.preimage_map]
    change IsLocalRing.residue _ ((Spec.preimage (integralBase σ p)).hom p) = 0
    rw [map_natCast, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change ‖ιₚ (p : ℂ)‖ < 1
    simpa using norm_p_lt_one (p := p)
  have hm : m ≠ ⊥ := fun he ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 K) ≠ 0)
    (by simpa [he] using hp)
  exact hm

end Colmez.Vacuum
