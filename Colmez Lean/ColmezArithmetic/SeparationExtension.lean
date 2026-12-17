import ColmezArithmetic.SeparationSigns
import ColmezArithmetic.SeparationConductor

/-!
# Constructing the CM overfields with induced types

We adjoin a square root of a negative integer in an algebraic closure.
The argument also covers the case when the root already belongs to the
base field. No irreducibility assumption on X² + d is needed.
-/

noncomputable section
open NumberField New InfinitePlace IntermediateField
open scoped Classical IntermediateField
namespace Colmez

variable {K L M : Type} [Field K] [Field L] [Field M]

/-- The embeddings chosen at infinity upstairs restrict to the original
CM type. -/
def TypeExtends [CMType K] [CMType L] (j : K →+* L) : Prop :=
  ∀ v : InfinitePlace L, ∃ w : InfinitePlace K, (Φ v).comp j = Φ w

theorem TypeExtends.comp [CMType K] [CMType L] [CMType M] {j : K →+* L} {k : L →+* M}
    (hk : TypeExtends k) (hj : TypeExtends j) : TypeExtends (k.comp j) := by
  intro v
  obtain ⟨u, hu⟩ := hk v
  obtain ⟨w, hw⟩ := hj u
  exact ⟨w, by rw [← RingHom.comp_assoc, hu, hw]⟩

theorem TypeExtends.chosen [CMType K] [CMType L] {j : K →+* L} (h : TypeExtends j)
    (v : InfinitePlace L) : (Φ v).comp j = Φ (v.comap j) := by
  obtain ⟨w, hw⟩ := h v
  have he := congrArg InfinitePlace.mk hw
  rw [← comap_mk, mk_Φ, mk_Φ] at he
  rwa [he]

/-- Every CM extension admits the induced type. -/
theorem exists_induced_type (K L : Type) [Field K] [Field L] [CMType K]
    [NumberField L] [IsCMField L] (j : K →+* L) : ∃ _ : CMType L, TypeExtends j := by
  have h (v : InfinitePlace L) : ∃ e : L →+* ℂ,
      InfinitePlace.mk e = v ∧ e.comp j = Φ (v.comap j) := by
    have hm : InfinitePlace.mk (v.embedding.comp j) = InfinitePlace.mk (Φ (v.comap j)) := by
      rw [← comap_mk, mk_embedding, mk_Φ]
    rcases mk_eq_iff.mp hm with he | he
    · exact ⟨_, mk_embedding v, he⟩
    · exact ⟨_, (mk_conjugate_eq v.embedding).trans (mk_embedding v),
        (ComplexEmbedding.conjugate_comp _ _).trans he⟩
  choose e he he' using h
  let t : CMType L := { Φ := e, mk_Φ := he }
  exact ⟨t, fun v => ⟨v.comap j, he' v⟩⟩

private theorem complex_imaginary {z : ℂ} {d : ℕ} (hd : 0 < d)
    (hz : z ^ 2 = -(d : ℂ)) : -z = star z := by
  have hs : (star z) ^ 2 = z ^ 2 := by rw [← star_pow, hz, star_neg, star_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · have hi := congrArg Complex.im he
    change ((starRingEnd ℂ) z).im = z.im at hi
    rw [Complex.conj_im] at hi
    have hi' : z.im = 0 := by linarith
    have hr := congrArg Complex.re hz
    rw [sq, Complex.mul_re, hi', Complex.neg_re, Complex.natCast_re] at hr
    nlinarith [sq_nonneg z.re, show (0 : ℝ) < d by exact_mod_cast hd]
  · exact he.symm

theorem cm_of_imaginary_adjoin (K : Type) [Field K] [CMType K]
    [NumberField L] [Algebra K L] {z : L} {d : ℕ} (hd : 0 < d)
    (hz : z ^ 2 = -(d : L)) (hg : Algebra.adjoin K {z} = ⊤) :
    IsCMField L := by
  apply isCMField_of_forall_exists_conj K
  intro x
  have hx : x ∈ Algebra.adjoin K {z} := hg.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = z := hx
    refine ⟨-x, fun φ => ?_⟩
    rw [map_neg]
    exact complex_imaginary hd (by rw [← map_pow, hz, map_neg, map_natCast])
  | algebraMap a =>
    exact ⟨algebraMap K L (star a), fun φ => map_star_complex (φ.comp (algebraMap K L)) a⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, fun φ => by rw [map_add, ha, hb, map_add, star_add]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, fun φ => by rw [map_mul, ha, hb, map_mul, star_mul, mul_comm]⟩

/-- The actual field K(√−d), as a simple algebraic extension. -/
theorem exists_imaginary_step (K : Type) [Field K] [CMType K] {d : ℕ} (hd : 0 < d) :
    ∃ (L : Type) (_ : Field L) (_ : CMType L) (_ : Algebra K L),
      TypeExtends (algebraMap K L) ∧ ∃ z : L, z ^ 2 = -(d : L) ∧ Algebra.adjoin K {z} = ⊤ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(d : AlgebraicClosure K)) (by decide : 0 < 2)
  let L := K⟮z⟯
  let y : L := AdjoinSimple.gen K z
  have hy : y ^ 2 = -(d : L) := by
    apply L.val.injective
    rw [map_pow, map_neg, map_natCast]
    exact hz
  have hL : NumberField L := NumberField.of_module_finite K L
  have hg : Algebra.adjoin K {y} = ⊤ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) z)).adjoin_gen_eq_top
  have hcm := cm_of_imaginary_adjoin K hd hy hg
  obtain ⟨t, ht⟩ := exists_induced_type K L (algebraMap K L)
  exact ⟨L, inferInstance, t, inferInstance, ht, y, hy, hg⟩

/-- The field H of the separation argument, with the originally
prescribed choices at infinity. -/
theorem exists_initial_cm_extension (K : Type) [Field K] [CMType K] :
    ∃ (H : Type) (_ : Field H) (_ : CMType H) (j : K →+* H),
      TypeExtends j ∧ ∃ i w : H, i ^ 2 = -1 ∧ w ^ 2 = -7 := by
  obtain ⟨L, _, _, _, hj, i, hi, -⟩ := exists_imaginary_step K (by decide : 0 < 1)
  obtain ⟨H, _, _, _, hk, w, hw, -⟩ := exists_imaginary_step L (by decide : 0 < 7)
  refine ⟨H, inferInstance, inferInstance, _, hk.comp hj, algebraMap L H i, w, ?_, ?_⟩
  · rw [← map_pow, hi, map_neg, map_natCast]
    norm_num
  · simpa using hw

end Colmez
