import ColmezArithmetic.MeasuredHodge

/-!
# Lifting a generator of the reduced cotangent module

A generator on a residue fibre lifts to a vector whose orbit contains
a unit multiple of the whole module. The scalar is allowed to depend
on the prime. This will give the kernel of the integral quotient map.
-/
noncomputable section
open Module SharedLean.CM
open scoped Classical Pointwise
namespace Colmez.Measured

variable {R D V A : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] {P : Ideal R} [Module (R ⧸ P) V]
    [IsScalarTower R (R ⧸ P) V] {f : D →ₗ[R] V}

theorem lift_generator [Module.Finite R D] (hp : P.IsMaximal) (hf : IsBaseChange (R ⧸ P) f)
    (g : A → End R D) (G : A → End (R ⧸ P) V) (hG : ∀ a x, G a (f x) = f (g a x))
    (u : V) (hu : ⊤ ≤ Submodule.span (R ⧸ P) (Set.range fun a => G a u)) :
    ∃ (v : D) (s : R), s ∉ P ∧ ∀ w, s • w ∈ Submodule.span R (Set.range fun a => g a v) := by
  let Q : Submodule R D := P • ⊤
  let hq := quotient_baseChange (M := D) P
  let e := hq.equiv.symm.trans hf.equiv
  have he (x : D) : e (Q.mkQ x) = f x := by
    change hf.equiv (hq.equiv.symm (_)) = _
    rw [hq.equiv_symm_apply,hf.equiv_tmul,one_smul]
  obtain ⟨v,hv⟩ : ∃ v, f v = u := by
    obtain ⟨y,hy⟩ := e.surjective u
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective y
    exact ⟨x,(he x).symm.trans hy⟩
  let N := Submodule.span R (Set.range fun a => g a v)
  have htop : (⊤ : Submodule R D) ≤ N ⊔ P • ⊤ := by
    intro x _
    have hx := hu (Submodule.mem_top (x := f x))
    have aux : ∀ y ∈ Submodule.span (R ⧸ P) (Set.range fun a => G a u), ∃ z ∈ N, f z = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a,rfl⟩ := hy
        exact ⟨_,Submodule.subset_span ⟨a,rfl⟩,(hG a v).symm.trans (congrArg (G a) hv)⟩
      | zero => exact ⟨0,N.zero_mem,map_zero _⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨a,ha,rfl⟩ := ha
        obtain ⟨b,hb,rfl⟩ := hb
        exact ⟨a+b,N.add_mem ha hb,map_add _ _ _⟩
      | smul a y _ hy =>
        obtain ⟨b,hb,rfl⟩ := hy
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨r • b,N.smul_mem r hb,by rw [map_smul]; exact (algebraMap_smul (R ⧸ P) r (f b)).symm⟩
    obtain ⟨z,hz,hez⟩ := aux _ hx
    refine Submodule.mem_sup.mpr ⟨z,hz,x-z,?_,add_sub_cancel _ _⟩
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (x-z) = 0
    apply e.injective
    rw [map_zero,he,map_sub,hez,sub_self]
  obtain ⟨s,hs,hd⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := D)) le_top htop
  have hsp : s ∉ P := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have ht := P.sub_mem h hs
    rwa [sub_sub_cancel] at ht))
  refine ⟨v,s,hsp,fun w => ?_⟩
  exact Submodule.mem_colon.mp (Submodule.mem_colon_iff_le.mpr hd) w (Submodule.mem_top)

end Colmez.Measured
