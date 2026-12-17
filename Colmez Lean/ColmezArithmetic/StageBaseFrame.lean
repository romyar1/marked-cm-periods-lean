import ColmezArithmetic.StageBaseChart

/-!
# Extension of primitive cyclic frames

A generator modulo a maximal ideal downstairs still generates modulo any
maximal ideal above it. The coordinate lines commute with scalar extension
because the larger ring of integers is projective over the smaller one.
-/
noncomputable section
open New New.Arakelov NumberField
open scoped Classical Pointwise
attribute [local instance 2000] New.instModuleObjInt
namespace Colmez.HodgeChart
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {n : ℕ} (C : HodgeChart K n) (T : Type) [Field T] [NumberField T] [Algebra K T]

theorem extend_lattice : (C.extend T).lattice = Submodule.span (𝓞 T)
    ((fun c : Fin n → K => algebraMap K T ∘ c) '' (C.lattice : Set (Fin n → K))) :=
  lieLattice_baseChange (C.cartesian T) C.sm C.chart

theorem extend_primitive {i : Fin n}
    (h : ∀ y : K, Pi.single i y ∈ C.lattice ↔ y ∈ (algebraMap (𝓞 K) K).range) (z : T) :
    Pi.single i z ∈ (C.extend T).lattice ↔ z ∈ (algebraMap (𝓞 T) T).range := by
  refine (single_mem_lieLattice_baseChange_iff (C.cartesian T) C.sm C.chart i z).trans ?_
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun y _ => y ∈ (algebraMap (𝓞 T) T).range)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨c,hc,rfl⟩
      obtain ⟨a,rfl⟩ := (h c).mp hc
      exact ⟨algebraMap (𝓞 K) (𝓞 T) a, by rw [← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]⟩
    · exact Subring.zero_mem _
    · exact fun _ _ _ _ ha hb => Subring.add_mem _ ha hb
    · intro a b _ hb
      rw [Algebra.smul_def]
      exact Subring.mul_mem _ ⟨a,rfl⟩ hb
  · rintro ⟨a,rfl⟩
    have ho : Pi.single i (1 : K) ∈ C.lattice := (h 1).mpr (Subring.one_mem _)
    have he : algebraMap (𝓞 T) T a = a • algebraMap K T 1 := by
      rw [Algebra.smul_def,map_one,mul_one]
    rw [he]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨1,ho,rfl⟩)

omit [NumberField K] [NumberField T] in
private theorem lift_smul (a : 𝓞 K) (u : Fin n → K) :
    algebraMap K T ∘ (a • u) = algebraMap (𝓞 K) (𝓞 T) a • (algebraMap K T ∘ u) := by
  funext j
  simp only [Function.comp_apply,Pi.smul_apply,Algebra.smul_def,map_mul,
    ← IsScalarTower.algebraMap_apply]

omit [NumberField K] [NumberField T] in
private theorem lift_add (u v : Fin n → K) :
    algebraMap K T ∘ (u + v) = (algebraMap K T ∘ u) + (algebraMap K T ∘ v) :=
  funext fun _ => map_add _ _ _

set_option maxHeartbeats 800000 in
theorem extend_cyclic {e : Fin n → E →ₐ[ℚ] K} (h : CyclicFrame e C.lattice)
    (P : Ideal (𝓞 T)) (hp : P.IsMaximal) :
    ∃ m ∈ (C.extend T).lattice,
      (C.extend T).lattice ≤ Submodule.span (𝓞 T)
        (Set.range fun a : 𝓞 E => fun i => algebraMap K T (e i a) * m i) ⊔
          P • (C.extend T).lattice := by
  let Q := P.comap (algebraMap (𝓞 K) (𝓞 T))
  have hq : Q.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 K) P
  obtain ⟨m,hm,hgen⟩ := h.cyclic Q hq
  let W := Submodule.span (𝓞 T)
    (Set.range fun a : 𝓞 E => fun i => algebraMap K T (e i a) * algebraMap K T (m i))
  have lift (u : Fin n → K) (hu : u ∈ C.lattice) :
      algebraMap K T ∘ u ∈ (C.extend T).lattice := by
    rw [extend_lattice]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  refine ⟨_,lift m hm,?_⟩
  conv_lhs => rw [extend_lattice]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (hgen hx)
  change algebraMap K T ∘ (u + v) ∈ W ⊔ P • (C.extend T).lattice
  rw [lift_add]
  apply Submodule.add_mem_sup
  · change algebraMap K T ∘ u ∈ W
    refine Submodule.span_induction (p := fun y _ => algebraMap K T ∘ y ∈ W) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨a,funext fun j => (map_mul _ _ _).symm⟩
    · simp
    · intro u v _ _ hu hv
      rw [lift_add]
      exact W.add_mem hu hv
    · intro a u _ hu
      rw [lift_smul]
      exact W.smul_mem _ hu
  · refine Submodule.smul_induction_on (p := fun y =>
      algebraMap K T ∘ y ∈ P • (C.extend T).lattice) hv ?_ ?_
    · intro a ha y hy
      rw [lift_smul]
      exact Submodule.smul_mem_smul ha (lift y hy)
    · intro a b ha hb
      rw [lift_add]
      exact Submodule.add_mem _ ha hb


set_option maxHeartbeats 600000 in
theorem extend_frame {e : Fin n → E →ₐ[ℚ] K} (h : CyclicFrame e C.lattice)
    (f : K →ₐ[ℚ] T) (hf : f.toRingHom = algebraMap K T) :
    CyclicFrame (fun i => f.comp (e i)) (C.extend T).lattice := by
  have ha (b : K) : f b = algebraMap K T b := DFunLike.congr_fun hf b
  refine ⟨?_,?_,fun i => C.extend_primitive T (h.primitive i)⟩
  · intro a x hx
    rw [extend_lattice] at hx ⊢
    simp only [AlgHom.comp_apply,ha]
    let W := Submodule.span (𝓞 T) ((fun u : Fin n → K => algebraMap K T ∘ u) ''
      (C.lattice : Set (Fin n → K)))
    refine Submodule.span_induction
      (p := fun y _ => (fun i => algebraMap K T (e i a) * y i) ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u,hu,rfl⟩
      exact Submodule.subset_span ⟨_,h.stable a u hu,funext fun i => map_mul _ _ _⟩
    · simp only [Pi.zero_apply,mul_zero]
      exact W.zero_mem
    · intro u v _ _ hu hv
      simpa only [Pi.add_apply,mul_add,Pi.add_def] using W.add_mem hu hv
    · intro b u _ hu
      simpa only [Pi.smul_apply,Pi.smul_def,mul_smul_comm] using W.smul_mem b hu
  · intro P hp
    simp only [AlgHom.comp_apply,ha]
    exact C.extend_cyclic T h P hp

end Colmez.HodgeChart
