import ColmezArithmetic.ExtensionBaseCyclic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Colon

/-!
# A simultaneous generator around finitely many primes

The Chinese remainder theorem combines the local generators above one
nonzero integer. Nakayama's lemma gives a single multiplier coprime to
that integer clearing the cokernel of the resulting map.
-/
noncomputable section
open NumberField Module
open scoped Classical Pointwise
namespace Colmez.Generator
variable {R V A : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (M : Submodule R V)

section
variable {J : Type} [Fintype J] (P : J → Ideal R)

theorem approximate (hp : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (m : J → V) (hm : ∀ i, m i ∈ M) : ∃ x ∈ M, ∀ i, m i - x ∈ P i • M := by
  have key (i : J) : ∃ r : R, 1 - r ∈ P i ∧ ∀ j, j ≠ i → r ∈ P j := by
    have hh : ∀ j ∈ ({i} : Finset J)ᶜ, IsCoprime (P i) (P j) := by
      intro j hj
      exact hp (Ne.symm (by simpa using hj))
    obtain ⟨u,hu,r,hr,he⟩ := (Ideal.isCoprime_biInf hh).exists
    refine ⟨r,by rw [← he,add_sub_cancel_right]; exact hu,?_⟩
    simpa using hr
  choose r hr hk using key
  let x := ∑ i, r i • m i
  refine ⟨x,M.sum_mem (fun i _ => M.smul_mem _ (hm i)),fun i => ?_⟩
  have eq : m i - x = ∑ j, ((if j = i then 1 else 0 : R) - r j) • m j := by
    simp only [sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul]
    simp [x]
  rw [eq]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ (hm j)
  by_cases he : j = i
  · subst j
    simpa using hr i
  · rw [ite_eq_right he,zero_sub]
    exact (P i).neg_mem (hk j i (Ne.symm he))

end

variable (t : A → End R V)

def orbit (m : V) : Submodule R V := Submodule.span R (Set.range fun a => t a m)

theorem orbit_congr (ht : ∀ a x, x ∈ M → t a x ∈ M) {P : Ideal R}
    {m x : V} (hm : m - x ∈ P • M) :
    orbit t m ≤ orbit t x ⊔ P • M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  have h : t a (m - x) ∈ P • M := by
    refine Submodule.smul_induction_on (p := fun y => t a y ∈ P • M) hm ?_ ?_
    · intro c hc y hy
      rw [map_smul]
      exact Submodule.smul_mem_smul hc (ht a y hy)
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  exact Submodule.mem_sup.mpr ⟨t a x,Submodule.subset_span ⟨a,rfl⟩,_,h,by
    rw [map_sub,add_sub_cancel]⟩

set_option maxHeartbeats 800000 in
theorem common [Ring.HasFiniteQuotients R] (hfg : M.FG)
    (ht : ∀ a x, x ∈ M → t a x ∈ M)
    (h : ∀ P : Ideal R, P.IsMaximal → ∃ m ∈ M, M ≤ orbit t m ⊔ P • M)
    (c : R) (hc : c ≠ 0) :
    ∃ x ∈ M, ∃ d : R, IsCoprime d c ∧ ∀ y ∈ M, d • y ∈ orbit t x := by
  let J := {P : Ideal R | c ∈ P ∧ P.IsMaximal}
  have hj : J.Finite := (Ring.HasFiniteQuotients.finite_setOfPred_mem c hc).subset fun _ h => h.1
  let := hj.fintype
  let P : J → Ideal R := Subtype.val
  have hp (i : J) : (P i).IsMaximal := i.property.2
  have hpair : Pairwise (fun i j => IsCoprime (P i) (P j)) :=
    fun _ _ hij => Ideal.isCoprime_of_isMaximal (mt Subtype.ext hij)
  choose m hm hg using fun i => h (P i) (hp i)
  obtain ⟨x,hx,happrox⟩ := approximate M P hpair m hm
  let I := (orbit t x).colon M
  have hi : I ⊔ Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨Q,hQ,hle⟩ := Ideal.exists_le_maximal _ hne
    let i : J := ⟨Q,(le_sup_right.trans hle : Ideal.span {c} ≤ Q) (Ideal.mem_span_singleton_self c),hQ⟩
    have hcover : M ≤ orbit t x ⊔ P i • M :=
      (hg i).trans (sup_le (orbit_congr M t ht (happrox i)) le_sup_right)
    obtain ⟨d,hd,hdiv⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      hfg le_rfl hcover
    have hdi : d ∈ I := Submodule.mem_colon_iff_le.mpr hdiv
    have hdq : d ∈ P i := (le_sup_left.trans hle : I ≤ Q) hdi
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have hh := (P i).sub_mem hdq hd
      rwa [sub_sub_cancel] at hh))
  obtain ⟨d,hd,b,hb,he⟩ := Submodule.mem_sup.mp (show (1 : R) ∈ I ⊔ Ideal.span {c} by
    rw [hi]; exact Submodule.mem_top)
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨x,hx,d,⟨1,r,by rw [one_mul,mul_comm r]; exact he⟩,Submodule.mem_colon.mp hd⟩

end Colmez.Generator
