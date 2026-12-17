/-
The chart pullback argument is adapted from Axiom Math, erh-totally-real,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0,
lean/New/Derivatives/Vacuum/IntegralCMStageCyclicLie.lean, lines 96–142.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ExtensionBaseResidue
import ColmezArithmetic.PresentedPair
import ColmezArithmetic.ChartIndex
import New.Derivatives.Vacuum.YuanZhangLieLatticeRows

/-!
# From charts on the geometric special fibres to the Lie lattice

We realise each maximal ideal of the base over one geometric valuation
ring. Separating eigenvectors there imply cyclicity of the specialised
Lie lattice at that particular ideal.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix
open scoped Classical
namespace Colmez
open Generator
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L}


def Generator.SpecialRows (E : Type) [Field E] [NumberField E] (σ : L →+* ℂ)
    (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
    let R := embValRing (p := p)
    let Ω := IsLocalRing.ResidueField R
    let ρ := IsLocalRing.residue R
    let A' := (Over.pullback (localBase σ p)).obj A
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {W : A'.left.Opens} {z : κ → Γ(A'.left,W)}
      {m : 𝓞 E → Matrix κ κ R}, IsLieChart A' (𝟙 _) W z m →
      ∀ w ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → κ → Ω) (μ : J → Ω) (a : 𝓞 E),
      Function.Injective μ ∧
      (∀ j v, (∀ b ∈ w.asIdeal, (m b).map ρ *ᵥ v = 0) →
        G j ⬝ᵥ ((m a).map ρ *ᵥ v) = μ j * (G j ⬝ᵥ v)) ∧
      ∀ v, (∀ b ∈ w.asIdeal, (m b).map ρ *ᵥ v = 0) →
        (∀ j, G j ⬝ᵥ v = 0) → v = 0

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2400000 in
theorem PrimitiveEigen.cyclicFrame_of_rows (C : PrimitiveEigen A e) (σ : L →+* ℂ)
    (sm : SmoothOfRelativeDimension n A.hom)
    (h : ∀ p [Fact (Nat.Prime p)] [PadicPlace p], SpecialRows E σ A p) :
    CyclicFrame e (lieLattice A C.z) := by
  refine ⟨C.stable,?_,C.primitive⟩
  intro Q hQ
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  obtain ⟨p,hp,hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem hQ.isPrime
    (Ideal.absNorm Q) (mt Ideal.absNorm_eq_zero_iff.mp hQ0) (Ideal.absNorm_mem Q)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨pl,hpl⟩ := place_over σ Q hpQ
  let : PadicPlace p := pl
  let R := embValRing (p := p)
  let ρ := IsLocalRing.residue R
  let g := localMap σ p
  have hker : RingHom.ker (ρ.comp g) = Q := by
    rw [residue_kernel]
    ext x
    exact (mem_placeOfEmb _ x).trans (hpl x).symm
  obtain ⟨W,z,m,hW⟩ := exists_isLieChart (O := 𝓞 E) sm (localBase σ p)
  have hbc := isGroupBaseChange_counit (O := 𝓞 E) (localBase σ p) (A := A)
  have hW1 : IsLieChart A (𝟙 (Spec (of R)) ≫ localBase σ p) W z m := by
    have h := hW (φ := 𝟙 (of R)) (t := 𝟙 (Spec (of R)) ≫ localBase σ p)
      (by rw [Spec.map_id])
    exact h
  have hrows := h p (IsLieChart.baseChange hbc hW1)
  have hΩ : IsLieChart A (Spec.map (ofHom (ρ.comp g))) W z
      fun a : 𝓞 E => (m a).map (ofHom ρ) :=
    hW (φ := ofHom ρ) (by
      change Spec.map (ofHom ρ) ≫ Spec.map (ofHom g) = _
      rw [← Spec.map_comp,← ofHom_comp])
  exact ERH.MarkedCotangent.h_cyc_lieLattice_of_rows sm (fun i => (e i).toRingHom)
    C.chart (fun _ => rfl) C.stable Q p hpQ (ρ.comp g) hker hΩ hrows

end Colmez
