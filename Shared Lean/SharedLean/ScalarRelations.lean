import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Linear extension from relations over the ground field

A possibly infinite family of functions with values in a field k is
given prescribed values in an extension field K. It suffices to test
finite k-linear relations. The resulting K-linear map is defined on
the entire space of K-valued functions.
-/
noncomputable section
open Module Finset
open scoped Classical
namespace SharedLean.ScalarRelations
variable {k K ι X : Type*} [Field k] [Field K] [Algebra k K]
    (u : ι → X → k) (w : ι → K)

def Respects : Prop :=
  ∀ (s : Finset ι) (q : ι → k), (∀ x, ∑ i ∈ s, q i * u i x = 0) →
    ∑ i ∈ s, algebraMap k K (q i) * w i = 0

theorem scalar_relations (h : Respects u w) (s : Finset ι) (z : ι → K)
    (hz : ∀ x, ∑ i ∈ s, z i * algebraMap k K (u i x) = 0) :
    ∑ i ∈ s, z i * w i = 0 := by
  let b := Module.Free.chooseBasis k K
  let t := s.biUnion fun i => (b.repr (z i)).support
  have expand (i) (hi : i ∈ s) :
      ∑ j ∈ t, algebraMap k K (b.repr (z i) j) * b j = z i := by
    have he := b.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    simp only [Algebra.smul_def] at he
    refine Eq.trans (Finset.sum_subset (s₁ := (b.repr (z i)).support)
      (s₂ := t) (fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩) ?_).symm he
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  have relation (j) : ∑ i ∈ s, algebraMap k K (b.repr (z i) j) * w i = 0 := by
    apply h s (fun i => b.repr (z i) j)
    intro x
    let l := b.coord j
    have he := congrArg l (hz x)
    have e (i) : l (z i * algebraMap k K (u i x)) = b.repr (z i) j * u i x := by
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
      rfl
    simpa only [map_sum,map_zero,e] using he
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, b j * (algebraMap k K (b.repr (z i) j) * w i) := by
      refine sum_congr rfl fun i hi => ?_
      conv_lhs => rw [← expand i hi,Finset.sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_comm _ (b j),mul_assoc]
    _ = 0 := by rw [sum_comm]; simp only [← Finset.mul_sum,relation,mul_zero,sum_const_zero]

theorem extend (h : Respects u w) :
    ∃ P : (X → K) →ₗ[K] K, ∀ i, P (fun x => algebraMap k K (u i x)) = w i := by
  let f := Finsupp.linearCombination K (fun i x => algebraMap k K (u i x))
  let g := Finsupp.linearCombination K w
  have ker (z : ι →₀ K) (hz : f z = 0) : g z = 0 := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum] at hz
    apply scalar_relations u w h z.support z
    intro x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hz x
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨P,hP⟩ := (g.comp r).exists_extend
  have eval (z : ι →₀ K) : P (f z) = g z := by
    have he : f (r (f.rangeRestrict z)) = f z :=
      congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict z))
    have eq := ker (r (f.rangeRestrict z) - z) (by rw [map_sub,he,sub_self])
    rw [map_sub,sub_eq_zero] at eq
    exact (LinearMap.congr_fun hP (f.rangeRestrict z)).trans eq
  exact ⟨P,fun i => by simpa [f,g] using eval (Finsupp.single i 1)⟩

theorem respects_of_linear (P : (X → K) →ₗ[K] K)
    (hp : ∀ i, P (fun x => algebraMap k K (u i x)) = w i) : Respects u w := by
  intro s q h
  have hz : ∑ i ∈ s, algebraMap k K (q i) • (fun x => algebraMap k K (u i x)) = (0 : X → K) := by
    funext x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,map_zero]
      using congrArg (algebraMap k K) (h x)
  simpa only [map_sum,map_smul,hp,map_zero,smul_eq_mul] using congrArg P hz

end SharedLean.ScalarRelations
