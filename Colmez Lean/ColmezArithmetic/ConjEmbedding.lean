/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
PhysicalHalfIdealSignedVacuum.lean, lines 158–237 and 668–675,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilSignedClass
import New.Derivatives.Vacuum.GeometricThetaCube
import New.Derivatives.Vacuum.StageConjugateBound

/-!
# An embedding by a power of the given signed line
-/

noncomputable section
namespace Colmez.Vacuum.SignedPower

open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.Space New.ThetaTori
open ERH.VacuumDescent ERH.VacuumDescent.AppellHumbertLine ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 850000

section ThetaPowers

variable {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
  {I J K : Type} [Finite J] [Finite K] {L : LineBundle A.left I} {M : LineBundle A.left J}
  {N : LineBundle A.left K} {H : RealComplexForm V} {ψ : V → ℂ}

/-- Any finite theta system of the specified tensor degree has the corresponding
multiple of the primitive class. This also applies to incomplete systems. -/
theorem class_of_power (u : Uniformisation A V) (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) (q : IsThetaQuotient u L H ψ) (d : ℕ)
    {a : V → J → ℂ} {φ : V → ℂ} (c : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M (d • H) φ a)
    (hφ : ∀ l ∈ u.lattice, φ l = ψ l ^ d) :
    M.picClass = d • L.picClass := by
  obtain ⟨S, T, _, _, U, D, f, g, ⟨up⟩, ⟨lo⟩, cls⟩ := q
  have prod := c.mul (lo.pow d)
  have form : d • H + d • (2 • H) = d • (3 • H) := by
    ext x y
    simp only [_root_.add_apply, _root_.smul_apply, nsmul_eq_mul]
    ring
  rw [form] at prod
  have eqn := picClass_eq_of_matching_factors u emb par prod (up.pow d) (fun l hl ↦ by
    change (ψ l ^ 3) ^ d = φ l * (ψ l ^ 2) ^ d
    rw [hφ l hl]
    rw [← mul_pow]
    congr 1
    ring)
  rw [LineBundle.picClass_mul, LineBundle.picClass_pow, LineBundle.picClass_pow] at eqn
  rw [cls, smul_sub]
  exact eq_sub_of_add_eq eqn

omit [IsAbelianScheme A] [Finite J] [Finite K] in
/-- A finite linear system tensored with a projective embedding still separates
all points over every ring. On a common chart the second factor has diagonal
transition one. -/
private theorem embedding_mul_system (emb : N.IsProjEmbedding A.hom) (sys : M.IsLinearSystem) :
    (N.mul M).IsProjEmbedding A.hom := by
  refine ⟨emb.isLinearSystem.mul sys, emb.isProper, ?_⟩
  rintro ⟨i,j⟩ B x y hx hy coords base
  obtain ⟨hxN,hxM⟩ := landsIn_inf.mp hx
  obtain ⟨hyN,hyM⟩ := landsIn_inf.mp hy
  apply emb.eq_of_transition_eq hxN hyN _ base
  intro k
  simpa [LineBundle.transition_self, hxM, hyM] using coords (k,j)

private theorem double_form (C H : RealComplexForm V) (m : ℕ) :
    2 • C + 2 • (m • H + -C) = (2 * m) • H := by
  ext x y
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- A positive theta quotient has a projectively embedding power on the given
variety. Subtract the embedding form from a large multiple of the target form
and use its basepoint-free square to retain the embedding in the tensor product. -/
theorem exists_projectivePower (u : Uniformisation A V) (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) (q : IsThetaQuotient u L H ψ)
    (t : IsAmpleType (L := u.lattice) H ψ) :
    ∃ (d : ℕ) (_ : 0 < d) (S : Type) (_ : Finite S) (B : LineBundle A.left S),
      B.picClass = d • L.picClass ∧ B.IsProjEmbedding A.hom := by
  obtain ⟨C, χ, a, aux, pos⟩ := u.appell_humbert emb par
  obtain ⟨m,hm0,hm⟩ := (t.eventually_isPosRiemann_smul_sub C).exists
  let F := m • H + -C
  let ξ := ψ ^ m * χ⁻¹
  have hF : IsAppellHumbert (L := u.lattice) F ξ := (t.isAppellHumbert.nsmul m).add aux.isAppellHumbert.neg
  obtain ⟨J, _, D, b, diff, _⟩ := exists_algebraic_theta_power u aux par hF 2 (by decide)
  let B := (N.pow 2).mul D
  have coords := (aux.pow 2).mul diff
  have form : 2 • C + 2 • F = (2 * m) • H := double_form C H m
  rw [form] at coords
  refine ⟨2*m, Nat.mul_pos (by decide) hm0.bot_lt, _, inferInstance, B,
    class_of_power u emb par q _ coords ?_, embedding_mul_system (emb.pow (by decide : 2 ≠ 0)) diff.isLinearSystem⟩
  intro l hl
  change χ l ^ 2 * (ψ l ^ m * (χ l)⁻¹) ^ 2 = ψ l ^ (2*m)
  rw [Nat.mul_comm 2 m, pow_mul]
  field_simp [aux.isAppellHumbert.ne_zero hl]

end ThetaPowers

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {I J : Type} {L : LineBundle A.left I} [Finite J] {N : LineBundle A.left J}

theorem signed_embedding {u : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    (h : SignedLine u L) (lat : u.lattice = realLattice E Unit)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw) :
    ∃ (d : ℕ) (_ : 0 < d) (S : Type) (_ : Finite S) (B : LineBundle A.left S),
      B.picClass = d • L.picClass ∧ B.IsProjEmbedding A.hom := by
  exact exists_projectivePower u emb par h.quotient
    (lat ▸ isAmpleType_realLattice (cmActionFock_traceOneStarInt E Unit))

end Colmez.Vacuum.SignedPower
