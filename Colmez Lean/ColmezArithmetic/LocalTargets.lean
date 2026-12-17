import ColmezArithmetic.LocalResidue

/-!
# Targets of actual exits and the exceptional dyadic progression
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

/-- All long marks give the same good-prime exit test. -/
theorem exit_long (hp : ¬p.val ∣ a.Q) {v : InfinitePlace s.L} (hv : v ∈ s.long) (l : ℕ) :
    s.exitsAt M B p ι v l ↔ s.exitsAt M B p ι s.w l := by
  have he := (s.test_good M B p ι hp v l).symm.trans (s.long_residue M B p ι hv l)
  rw [s.fraction_good M B p ι hp] at he
  split_ifs at he <;> simp_all

omit [IsGalois ℚ K] in
theorem target_conjugate {v : InfinitePlace s.L} {l : ℕ} (he : s.exitsAt M B p ι v l) :
    Φ (s.targetAt M B p ι v l) =
      ComplexEmbedding.conjugate ((ω.comp M.ι).comp
        ((padicPrimeLift p (s.restricted M B p ι)).frob ^ l • s.label M v)).toRingHom := by
  let σ := (ω.comp M.ι).comp
    ((padicPrimeLift p (s.restricted M B p ι)).frob ^ l • s.label M v)
  have hn : σ ∉ (s.field.induce S).val := he
  have hm : (ComplexEmbedding.conjugate σ.toRingHom).toRatAlgHom ∈ (s.field.induce S).val :=
    ((s.field.induce S).property σ).mpr hn
  have hd := s.represents.place hm
  change Φ (InfinitePlace.mk (ComplexEmbedding.conjugate σ.toRingHom)) =
    ComplexEmbedding.conjugate σ.toRingHom at hd
  rw [InfinitePlace.mk_conjugate_eq] at hd
  exact hd

omit [IsGalois ℚ K] in
/-- No CM structure is needed on the splitting field itself. Compute
conjugation in the specified complex realization of the target. -/
theorem long_collision (hp : ¬p.val ∣ a.Q) (hc : D x * A x = T x)
    {v : InfinitePlace s.L} (hv : v ∈ s.long) {l : ℕ} (he : s.exitsAt M B p ι v l)
    (ht : s.targetAt M B p ι v l ∈ s.long) : D x ∣ p.val ^ l + 1 := by
  let := a.t
  let z := s.ζ ^ A x
  let P := padicPrimeLift p (s.restricted M B p ι)
  have hn : ¬ p.val ∣ a.Q * D x := by
    intro hd
    rcases p.property.dvd_mul.mp hd with hq | hD
    · exact hp hq
    · exact hp ((p.property.dvd_of_dvd_pow hD).trans a.refined.two_dvd)
  have hm : 0 < a.Q * D x := Nat.mul_pos a.Q_pos (D_pos _)
  have hz : IsPrimitiveRoot z (a.Q * D x) := a.refined.coordinate_root s.prim hc
  have hf : (P.frob ^ l) (s.label M v z) = (s.label M v z) ^ (p.val ^ l) := by
    simpa using P.coset_power_root 1 1 hm (hz.map_of_injective (s.label M v).injective) hn l
  have hl : Φ (s.targetAt M B p ι v l) z = Φ v z :=
    (Set.mem_toFinset.mp ht).2.trans (Set.mem_toFinset.mp hv).2.symm
  rw [s.target_conjugate M B p ι he] at hl
  change star ((ω.comp M.ι) ((P.frob ^ l) (s.label M v z))) = Φ v z at hl
  have ha : (ω.comp M.ι) (s.label M v z) = Φ v z := AlgHom.congr_fun (s.label_spec M v) z
  rw [hf, map_pow, ha, star_pow] at hl
  have hz' := hz.map_of_injective (Φ v).injective
  have hinv : star (Φ v z) = (Φ v z)⁻¹ := (Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one hz'.pow_eq_one hm.ne')).symm
  rw [hinv, inv_pow] at hl
  apply (dvd_mul_left (D x) a.Q).trans
  apply hz'.dvd_of_pow_eq_one
  rw [pow_succ, inv_eq_iff_eq_inv.mp hl, inv_mul_cancel₀ (hz'.ne_zero hm.ne')]

omit [IsGalois ℚ K] in
theorem exit_mass (hp : ¬p.val ∣ a.Q) (v : InfinitePlace s.L) (L : Finset ℕ)
    (hL : ∀ l ∈ L, 0 < l ∧ s.exitsAt M B p ι v l) :
    Local.mass p.val L ≤ 1 / (p.val - 1 : ℝ) - s.radius M B p ι v := by
  let f := fun l : ℕ => if 0 < l then
    residueExit (s.localType M) (s.label M v) p (s.restricted M B p ι) l *
      (p.val : ℝ)⁻¹ ^ l else 0
  have hs := residueExit_hasSum (s.localType M) (s.label M v) p (s.restricted M B p ι)
  have ha : HasSum (fun n => f (n + 1)) (1 / (p.val - 1 : ℝ) - s.radius M B p ι v) := by
    simpa [f, radius] using hs
  rw [hasSum_nat_add_iff] at ha
  have hf : HasSum f (1 / (p.val - 1 : ℝ) - s.radius M B p ι v) := by
    simpa [show f 0 = 0 by simp [f]] using ha
  apply le_trans _ ((hf.summable.sum_le_tsum L (fun i _ => by
    unfold f residueExit
    split <;> positivity)).trans_eq hf.tsum_eq)
  apply Finset.sum_le_sum
  intro l hl
  unfold f
  rw [ite_eq_left (hL l hl).1, s.test_good M B p ι hp, ite_eq_left (hL l hl).2, one_mul]

end Colmez.ChosenBottom.Stage
