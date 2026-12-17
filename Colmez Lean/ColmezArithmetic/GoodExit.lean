import ColmezArithmetic.GoodResidue

/-!
# The actual arithmetic Frobenius target of a nonintegral direction
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open MatrixCongruence MatrixFactors PowerSeries

variable {F : PowerSeries ℂ_[p.val]} {v w : InfinitePlace s.L} {h : ℕ}

omit [IsGalois ℚ K] in
theorem dual_target (w : InfinitePlace s.L) :
    InfinitePlace.mk ((ω.comp M.ι).comp (dualLabel (s.label M w))).toRingHom = w := by
  have he : ((ω.comp M.ι).comp (dualLabel (s.label M w))).toRingHom =
      ComplexEmbedding.conjugate ((ω.comp M.ι).comp (s.label M w)).toRingHom :=
    RingHom.ext fun z => IsCMField.complexEmbedding_complexConj s.L
      ((ω.comp M.ι).comp (s.label M w)).toRingHom z
  rw [he, InfinitePlace.mk_conjugate_eq, s.label_spec]
  exact New.mk_Φ w

omit [IsGalois ℚ K] in
theorem frobenius_of_factor (hp : ¬p.val ∣ a.Q)
    (h0 : coeff 0 F = 1) (ha : MatrixFactors.Additive (valRingCp p.val) F)
    (hn : ∃ n, coeff n F ∉ valRingCp p.val)
    (hadj : ∀ z : 𝓞 s.L, Compared (integralSeries (valRingCp p.val))
      (rescale (s.valueAt M B p ι v z ^ p.val ^ h) F) (rescale (s.dualValueAt M B p ι w z) F)) :
    (padicPrimeLift p (s.restricted M B p ι)).frob ^ h • s.label M v =
      dualLabel (s.label M w) := by
  let ψ := s.restricted M B p ι
  let ρ := s.label M v
  let ρ' := dualLabel (s.label M w)
  have hm : ρ' ∈ residueFiber ρ p ψ h := by
    refine mem_filter.mpr ⟨mem_univ _, fun z => ?_⟩
    have hx : ‖s.valueAt M B p ι v z ^ p.val ^ h‖ ≤ 1 := by
      rw [norm_pow]
      apply pow_le_one₀ (norm_nonneg _)
      rw [valueAt, PadicComplex.norm_extends]
      exact norm_le_one_of_isIntegral (ψ.comp ρ.toRingHom) z.property
    have hy : ‖s.dualValueAt M B p ι w z‖ ≤ 1 := by
      rw [dualValueAt, PadicComplex.norm_extends]
      exact norm_le_one_of_isIntegral (ψ.comp ρ'.toRingHom) z.property
    have hd := Local.Good.distance_lt_one h0 ha hn hx hy (hadj z)
    change ‖(ψ (ρ' z) : ℂ_[p.val]) - (ψ (ρ z) : ℂ_[p.val]) ^ p.val ^ h‖ < 1 at hd
    rw [map_sub,map_pow]
    change ‖UniformSpace.Completion.coeRingHom (ψ (ρ' z)) -
      UniformSpace.Completion.coeRingHom (ψ (ρ z)) ^ p.val ^ h‖ < 1 at hd
    rw [← map_pow, ← map_sub] at hd
    exact (PadicComplex.norm_extends p.val _).symm.trans_lt hd
  rw [residueFiber_singleton ρ p ψ h (s.good_unramified p (ψ.comp ρ.toRingHom) hp),
    mem_singleton] at hm
  exact hm.symm

omit [IsGalois ℚ K] in
theorem target_of_frobenius
    (he : (padicPrimeLift p (s.restricted M B p ι)).frob ^ h • s.label M v =
      dualLabel (s.label M w)) :
    0 < h ∧ s.exitsAt M B p ι v h ∧ s.targetAt M B p ι v h = w := by
  have hh : s.exitsAt M B p ι v h := by
    rw [exitsAt, he]
    exact (dualLabel_mem (ω.comp M.ι) (s.field.induce S) (s.label M w)).mpr (s.label_mem M w)
  refine ⟨?_,hh,by rw [targetAt, he, s.dual_target M w]⟩
  apply Nat.pos_of_ne_zero
  intro hz
  subst h
  simp only [exitsAt, pow_zero, one_smul] at hh
  exact hh (s.label_mem M v)

end Colmez.ChosenBottom.Stage
