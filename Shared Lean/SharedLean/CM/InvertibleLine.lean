import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Trivializing an invertible module over a finite algebra above one base prime

Choose a vector and a functional simultaneously at every maximal ideal
above a fixed prime. Their rank-one endomorphism is scalar because the
module is invertible. Going up then clears a denominator in the base
ring that avoids the selected prime.
-/
noncomputable section
open Module TensorProduct Finset
open scoped Classical TensorProduct
namespace SharedLean.CM
variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

theorem crt_vector {ι : Type*} [Finite ι] {Q : ι → Ideal S}
    (hc : Pairwise fun i j => IsCoprime (Q i) (Q j)) (x : ι → M) :
    ∃ y : M, ∀ (i : ι) (f : Dual S M), Ideal.Quotient.mk (Q i) (f y) =
      Ideal.Quotient.mk (Q i) (f (x i)) := by
  let := Fintype.ofFinite ι
  choose r hr using fun i : ι => Ideal.exists_forall_sub_mem_ideal hc
    (fun j => if j = i then 1 else 0)
  refine ⟨∑ j, r j • x j,fun i f => ?_⟩
  have hh (j : ι) : Ideal.Quotient.mk (Q i) (r j) =
      Ideal.Quotient.mk (Q i) (if i = j then 1 else 0) :=
    Ideal.Quotient.eq.mpr (hr j i)
  rw [map_sum,map_sum, sum_eq_single i]
  · rw [map_smul,smul_eq_mul,map_mul,hh]
    simp
  · intro j _ hj
    rw [map_smul,smul_eq_mul,map_mul,hh]
    simp [Ne.symm hj]
  · simp

variable [Module.Invertible S M]

theorem line_evaluation (Q : Ideal S) (hQ : Q ≠ ⊤) :
    ∃ (x : M) (f : Dual S M), f x ∉ Q := by
  by_contra! h
  obtain ⟨t,ht⟩ := (Module.Invertible.linearEquiv S M).surjective 1
  have hm : contractLeft S M t ∈ Q := by
    obtain ⟨T,hT⟩ := TensorProduct.exists_finset t
    rw [hT,map_sum]
    exact Q.sum_mem fun i _ => h i.2 i.1
  change contractLeft S M t = 1 at ht
  apply hQ
  rw [Ideal.eq_top_iff_one,← ht]
  exact hm

theorem line_scalar {ι : Type*} [Finite ι] (Q : ι → Ideal S)
    (hm : ∀ i, (Q i).IsMaximal) (hi : Function.Injective Q) :
    ∃ (f : Dual S M) (y : M) (d : S), (∀ i, d ∉ Q i) ∧ ∀ z, f z • y = d • z := by
  have hc : Pairwise fun i j => IsCoprime (Q i) (Q j) :=
    fun i j h => Ideal.isCoprime_iff_sup_eq.mpr ((hm i).coprime_of_ne (hm j) (hi.ne h))
  choose x g hg using fun i => line_evaluation (M := M) (Q i) (hm i).ne_top
  obtain ⟨y,hy⟩ := crt_vector hc x
  obtain ⟨f,hf⟩ := crt_vector hc g
  have he (i) : f y ∉ Q i := by
    have hh : Ideal.Quotient.mk (Q i) (f y) = Ideal.Quotient.mk (Q i) (g i (x i)) :=
      (hf i (Dual.eval S M y)).trans (hy i (g i))
    rw [← Ideal.Quotient.eq_zero_iff_mem,hh]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (hg i)
  obtain ⟨d,hd⟩ := (Module.Invertible.toModuleEnd_bijective S M).surjective (f.smulRight y)
  have H (z : M) : f z • y = d • z := (LinearMap.congr_fun hd z).symm
  refine ⟨f,y,d,?_,H⟩
  intro i h
  have hz := congrArg f (H y)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  have hv : f y * f y ∈ Q i := hz.symm ▸ (Q i).mul_mem_right (f y) h
  exact (hm i).isPrime.mem_or_mem hv |>.elim (he i) (he i)

variable {R : Type*} [CommRing R] [Algebra R S] [Module.Finite R S]

theorem invertible_at_base (P : Ideal R) [P.IsMaximal] :
    ∃ (f : Dual S M) (y : M) (d : R), d ∉ P ∧ ∀ z, f z • y = algebraMap R S d • z := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := S) P).to_subtype
  have hm (Q : ↥(P.primesOver S)) : Q.val.IsMaximal := by
    have := Q.prop.1
    have := Q.prop.2
    exact Ideal.IsMaximal.of_liesOver_isMaximal Q.val P
  obtain ⟨f,y,d,hd,he⟩ := line_scalar (M := M) _ hm Subtype.val_injective
  have hnot : ¬(Ideal.span {d}).under R ≤ P := by
    intro h
    obtain ⟨Q,hle,hQ,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (Ideal.span {d}) h
    exact hd ⟨Q,hQ,⟨hp.symm⟩⟩ (hle (Ideal.subset_span (Set.mem_singleton d)))
  obtain ⟨r,hr,hP⟩ := Set.not_subset.mp hnot
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show algebraMap R S r ∈ Ideal.span {d} from hr)
  refine ⟨f,b • y,r,hP,fun z => ?_⟩
  rw [smul_comm,he,smul_smul,hb,mul_comm]

end SharedLean.CM
