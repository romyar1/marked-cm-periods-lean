import ColmezArithmetic.GoodLatticeRank

/-!
# Descent of a semilinear map to the residue fibre
-/

noncomputable section
namespace Colmez.Local.Good

open Module
open scoped Classical

variable {R M W : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup W] (P : Ideal R) [Module (R ⧸ P) W]

theorem descend_special (f : M →ₛₗ[Ideal.Quotient.mk P] W) :
    ∃ g : (M ⧸ (P • ⊤ : Submodule R M)) →ₗ[R ⧸ P] W,
      ∀ m : M, g (Submodule.Quotient.mk m) = f m := by
  let N : Submodule R M := P • ⊤
  have hk : N ≤ LinearMap.ker f := by
    refine Submodule.smul_le.mpr (fun r hr m _ => ?_)
    rw [LinearMap.mem_ker,map_smulₛₗ,Ideal.Quotient.eq_zero_iff_mem.mpr hr,zero_smul]
  let g := N.liftQ f hk
  refine ⟨{ toFun := g, map_add' := map_add _, map_smul' := ?_ },fun _ => rfl⟩
  intro r x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective N x
  rw [RingHom.id_apply,Module.Quotient.mk_smul_mk]
  exact map_smulₛₗ f a m

end Colmez.Local.Good
